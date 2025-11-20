#!/usr/bin/env python3

"""
Date: Feb 1, 2022
"""
#这里不用考虑具体的S盒，但是需要考虑哪个是S盒的输入，哪个是S盒的输出，因为建立中间共有活跃S盒以及目标函数时需要考虑：线性传播中S盒的输出掩码不为0，才是活跃的
from truncdiff import WordCRAFTD
from trunclinear import WordCRAFTL
import time
from gurobipy import *

class TruncatedDL(WordCRAFTD,WordCRAFTL):
    """
    This class is used to find a truncated DL trail for CRAFT block cipher
    """

    count = 0
    def __init__(self, r0, r1, rm, w0=3, wm=1,w1=4):
        """
        Initialize the main parameters of the DL trails

        :param r0 int: number of rounds covered by only the upper trail
        :param r1 int: number of rounds covered by only the lower trail
        :param rm int: number of rounds covered by both the lower and upper trails (middle part)
        :param w0 int: cost of active S-boxes in the upper trail
        :param w1 int: cost of active S-boxes in the lower trail
        :param wm int: cost of common active S-boxes between the upper and lower trails
        """

        super().__init__()
        self.lp_file_name = f"CRAFT_{r0}_{rm}_{r1}.lp"
        self.r0 = r0
        self.R0 = r0 + rm
        self.r1 = r1
        self.R1 = r1 + rm
        self.rm = rm
        self.w0 = w0
        self.w1 = w1
        self.wm = wm
        self.iterative = False


    def constraint_by_diff_xor(self, a, b, c):#差分路径的中间部分的异或传播
        """
        operation:
        (a, b) |----> c = a + b
        model:
        c - a >= 0
        c - b >= 0
        a + b - c >= 0
        """

        constraints = ""
        constraints += f"{c} - {a} >= 0\n"
        constraints += f"{c} - {b} >= 0\n"
        constraints += f"{a} + {b} - {c} >= 0\n"
        return constraints

    def constraint_by_linear_xor(self, a, b, c):#线性路径的中间部分的分支传播
        """
        operation:
        (a, b) |----> c = a + b
        model:
        c - a >= 0
        c - b >= 0
        a + b - c >= 0
        """

        constraints = ""
        constraints += f"{c} - {a} >= 0\n"
        constraints += f"{c} - {b} >= 0\n"
        constraints += f"{a} + {b} - {c} >= 0\n"
        return constraints

    def generate_upper_constraints(self):
        """
        Generate the constraints describing the propagation of
        upper differential trail
        """
        constraints = ""
        for rn in range(self.R0):#R0 = r0 + rm
            x_in = self.generate_round_x_variables(rn, ul="u")
            x_out = self.generate_round_x_variables(rn + 1, ul="u")

            middle_x = self.generate_round_x_variablesD(rn)  # 列混合中引入的中间变量
            x_sr = self.inv_permute_nibbles(x_out)  # 置换层的逆

            for nibble in [0,1,2,3]:

                if rn < self.r0:
                    constraints += self.constraint_by_trunc_xor(x_in[nibble + 0], x_in[nibble + 8],middle_x[nibble])  # 第一行
                    constraints += self.constraint_by_trunc_xor(middle_x[nibble], x_in[nibble + 12], x_sr[nibble])


                    constraints += self.constraint_by_trunc_xor(x_in[nibble + 4], x_in[nibble + 12],x_sr[nibble + 4])  # 第二行

                    constraints += self.constraints_by_equality(x_in[nibble + 8], x_sr[nibble + 8])  # 第三行

                    constraints += self.constraints_by_equality(x_in[nibble + 12], x_sr[nibble + 12])  # 第四行
                else:
                    constraints += self.constraint_by_diff_xor(x_in[nibble + 0], x_in[nibble + 8],middle_x[nibble])  # 第一行
                    constraints += self.constraint_by_diff_xor(middle_x[nibble], x_in[nibble + 12], x_sr[nibble])

                    # constraints += self.constraint_by_diff_xor(x_sr[nibble + 2], x_sr[nibble + 3], middle_x[nibble])
                    constraints += self.constraint_by_diff_xor(x_in[nibble + 4], x_in[nibble + 12],x_sr[nibble + 4])  # 第二行

                    constraints += self.constraints_by_equality(x_in[nibble + 8], x_sr[nibble + 8])  # 第三行

                    constraints += self.constraints_by_equality(x_in[nibble + 12],x_sr[nibble + 12])  # 第四行
                    # #注意中间部分的异或考虑差分相消
        return constraints

    def generate_lower_constraints(self):#线性掩码的传播应该按解密方向
        """
        Generate the constraints describing the propagation of
        lower linear trail
        """

        constraints = ""
        for rn in range(self.R1):#R1 = r1 + rm
            x_in = self.generate_round_x_variables(rn, ul="l")
            x_out = self.generate_round_x_variables(rn + 1, ul="l")

            middle_x = self.generate_round_x_variablesL(rn)  # 列混合中引入的中间变量
            x_sr = self.inv_permute_nibbles(x_out)  # 置换层的逆

            for nibble in [0,1,2,3]:#range(0, 4, 16):
                if rn < self.rm:
                    constraints += self.constraints_by_equality(x_in[nibble], x_sr[nibble])  # 第一行


                    constraints += self.constraints_by_equality(x_in[nibble + 4], x_sr[nibble + 4])  # 第二行

                    constraints += self.constraint_by_linear_xor(x_sr[nibble], x_sr[nibble + 8],x_in[nibble + 8])  # 第三行


                    constraints += self.constraint_by_linear_xor(x_sr[nibble + 4], x_sr[nibble + 12],middle_x[nibble])  # 第四行
                    constraints += self.constraint_by_linear_xor(middle_x[nibble], x_sr[nibble],x_in[nibble + 12])
                else:
                    constraints += self.constraints_by_equality(x_in[nibble], x_sr[nibble])  # 第一行


                    constraints += self.constraints_by_equality(x_in[nibble + 4], x_sr[nibble + 4])  # 第二行


                    constraints += self.constraint_by_trunc_linear_xor(x_sr[nibble], x_sr[nibble + 8],x_in[nibble + 8])  # 第三行

                    constraints += self.constraint_by_trunc_linear_xor(x_sr[nibble + 4], x_sr[nibble + 12],middle_x[nibble])  # 第四行
                    constraints += self.constraint_by_trunc_linear_xor(middle_x[nibble], x_sr[nibble],x_in[nibble + 12])

        return constraints

    def generate_linking_vars(self, rn):
        """
        Generate linking variables to model the common active
        S-boxes between upper and lower trails
        """

        s = [f"s_{rn}_{n}" for n in range(16)]
        self.milp_variables.extend(s)
        return s

    def generate_objective_function(self):
        """
        Generate objective function of MILP model
        """


        common_active_sboxes = []
        for r in range(self.rm):
            s = self.generate_linking_vars(r)
            for i in range(16):
                common_active_sboxes.append(f"{self.wm} {s[i]}")
        objective = " + ".join(common_active_sboxes)
        return objective

    def generate_objective0_function(self):
        """
        Generate objective function of MILP model
        """

        upper_active_sboxes = []
        for r in range(0, self.r0):
            xu = self.generate_round_x_variables(rn=r, ul="u")
            for i in range(16):
                upper_active_sboxes.append(f"{self.w0} {xu[i]}")#S盒的输入差不为零
        lower_active_sboxes = []

        for r in range(self.rm, self.R1):
            xl = self.generate_round_x_variables(rn=r, ul="l")#S盒的输出掩码不为零
            for i in range(16):
                lower_active_sboxes.append(f"{self.w1} {xl[i]}")

        common_active_sboxes = []
        for r in range(self.rm):
            s = self.generate_linking_vars(r)
            for i in range(16):
                common_active_sboxes.append(f"{self.wm} {s[i]}")
        if upper_active_sboxes == [] and lower_active_sboxes == []:
            objective  = " + ".join(common_active_sboxes)
        elif upper_active_sboxes == []:
            objective  = " + ".join(lower_active_sboxes) + " + " + \
                         " + ".join(common_active_sboxes)
        elif lower_active_sboxes == []:
            objective  = " + ".join(upper_active_sboxes) + " + " + \
                         " + ".join(common_active_sboxes)
        else:
            objective  = " + ".join(upper_active_sboxes) + " + " + \
                         " + ".join(lower_active_sboxes) + " + " + \
                         " + ".join(common_active_sboxes)
        return objective


    def make_model(self):
        """
        Generate the main constrain of our MILP model
        describing the propagation of differential trails in upper and linear trails in
        lower parts
        """

        constraints = "minimize\n"
        constraints += "0"
        constraints += "\nsubject to\n"
        constraints += self.generate_upper_constraints()
        #constraints += self.exclude_trivial_solution(self.r0 + 1,ul="u")#这里截断差分的非中间部分限制每一轮输入不为0，
        constraints += self.exclude_trivial_solution(ul="u")
        constraints += self.generate_lower_constraints()
        constraints += self.exclude_trivial_solution_linear(ul="l")
        objective0 = self.generate_objective0_function()
        constraints += f"{objective0} = 59 \n"
        objective = self.generate_objective_function()
        constraints += f"{objective} = 26\n"

        for rn in range(self.rm):
            s = self.generate_linking_vars(rn)
            xu = self.generate_round_x_variables(rn + self.r0, ul="u")
            xl = self.generate_round_x_variables(rn, ul="l")#rn
            for i in range(16):
                constraints += f"{xu[i]} - {s[i]} >= 0\n"
                constraints += f"{xl[i]} - {s[i]} >= 0\n"
                constraints += f"- {xu[i]} - {xl[i]} + {s[i]} >= -1\n"
        """if self.iterative == True:
            x_in = self.generate_round_x_variables(0, ul="u")
            # x_out = self.generate_round_x_variables(self.R1, ul="l")
            x_out = self.generate_round_x_variables(self.rm, ul="u")
            for i in range(16):
                constraints += f"{x_in[i]} - {x_out[i]} = 0\n"#这里为啥呢？？？？？？"""
        constraints += self.declare_binary_vars()
        constraints += "end"
        with open(self.lp_file_name, "w") as lpfile:
            lpfile.write(constraints)

    def find_truncated_DL_trail(self):
        """
        Solve the constructed model minimizing the number of active S-boxes
        """

        self.make_model()
        self.milp_model = read(self.lp_file_name)
        os.remove(self.lp_file_name)
        self.milp_model.setParam(GRB.Param.OutputFlag, True)
        start_time = time.time()
        ###################
        self.milp_model.optimize()
        ###################
        elapsed_time = time.time() - start_time
        time_line = "Total time to find the trail: %0.02f seconds\n".format(elapsed_time)
        objective_function = self.milp_model.getObjective()
        objective_value = objective_function.getValue()
        print(f"Number of active S-boxes: {objective_value}")

    def parse_solver_output(self):
        '''
        Extract the truncated characteristic from the solver output
        '''

        self.upper_trail = dict()
        self.lower_trail = dict()
        self.middle_part = dict()
        get_value_str = lambda t: str(int(self.milp_model.getVarByName(t).Xn))
        get_value_int = lambda t: int(self.milp_model.getVarByName(t).Xn)

        print("\nUpper Truncated Trail:\n")
        for r in range(self.R0 + 1):
            x_name = self.generate_round_x_variables(rn=r, ul="u")
            x_value = ''.join(list(map(get_value_str, x_name)))
            self.upper_trail[f"x_{r}"] = x_value
            print(x_value)
        print("\n%s\n%s" % ("+" * 16, "#" * 16))
        print("Lower Truncated Trail:\n")
        for r in range(self.R1 + 1):
            x_name = self.generate_round_x_variables(rn=r, ul="l")
            x_value = ''.join(list(map(get_value_str, x_name)))
            self.lower_trail[f"x_{r}"] = x_value
            print(x_value)
        print("\n%s\n%s" % ("#" * 16, "#" * 16))
        print("Middle Part:\n")
        for r in range(self.rm):
            s_name = self.generate_linking_vars(r)
            s_value = '*'.join(list(map(get_value_str, s_name))) + "*"
            self.middle_part[f"s_{r}"] = s_value
            print(s_value)
        s = []
        for r in range(self.rm):
            s.extend(self.generate_linking_vars(r))
        ncs = sum(list(map(get_value_int, s)))
        print(f"\nNumber of common active S-boxes: {ncs}")
        self.middle_part["as"] = ncs
        return self.upper_trail, self.middle_part, self.lower_trail

if __name__ == "__main__":
    r0, rm, r1 = 3, 8, 2
    w0, wm, w1 = 3, 1, 4

    bm = TruncatedDL(r0=r0, r1=r1, rm=rm, w0=w0, wm=wm,w1=w1)
    bm.iterative = False
    bm.find_truncated_DL_trail()
    bm.parse_solver_output()




