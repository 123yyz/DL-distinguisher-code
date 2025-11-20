"""
Date: Feb 9, 2022

This module can be used to find truncated linaer trail
with minimum number of active S-boxes for CRAFT block cipher.
"""
# 不用考虑具体的S盒，所以不需要考虑哪个是S盒的输入，哪个是S盒的输出
from statistics import mode
import time
import os
from gurobipy import *


class WordCRAFTL:
    """
    This class can be used to find a truncated linear trail
    with minimum number of active S-boxes for CRAFT block cipher.
    """
    count = 0

    def __init__(self, nrounds=1) -> None:
        WordCRAFTL.count += 1
        self.xor_counter = 0
        self.dummy_var = "d"
        self.nrounds = nrounds
        self.milp_variables = []
        self.milp_model = ''
        self.lp_file_name = f"CRAFT_{nrounds}r.lp"
        self.permute_nibbles = [0xf, 0xc, 0xd, 0xe, 0xa, 0x9, 0x8, 0xb, 0x6, 0x5, 0x4, 0x7, 0x1, 0x2, 0x3, 0x0]

    @staticmethod
    def ordered_set(seq):
        """
        This method eliminates duplicated elements in a given list,
        and returns a list in which each elements appears only once
        """

        seen = set()
        seen_add = seen.add
        return [x for x in seq if not (x in seen or seen_add(x))]

    def inv_permute_nibbles(self, state):
        temp = [0] * 16
        for i in range(16):
            temp[i] = state[self.permute_nibbles[i]]
        return temp

    def generate_round_x_variables(self, rn, ul="u"):
        """
        Generate the input variables of rn'th round

        :param rn int: round number
        :param ul str: 'u' or 'l' denoting whether it is a variable in upper or lower trail
        """

        x = [f"x{ul}_{rn}_{nibble}" for nibble in range(16)]
        self.milp_variables.extend(x)
        return x

    def generate_round_x_variablesL(self, rn):
        middle = [f"middleL_{rn}_{nibble}" for nibble in range(0,4)]
        self.milp_variables.extend(middle)
        return middle



    def constraint_by_trunc_linear_xor(self, a, b, c, model=2):
        """
        operation:
        (a, b) |----> c = a + b
        model 1:
        a + b + c >= 2 d
        d >= a
        d >= b
        d >= c
        model 2:
        a + b - c >= 0
        a - b + c >= 0
        - a + b + c >= 0
        """

        constraints = ""
        if model == 1:
            d = f"{self.dummy_var}_{self.xor_counter}"
            self.milp_variables.append(d)
            constraints += f"{a} + {b} + {c} -  2 {d} >= 0\n"
            constraints += f"{d} - {a} >= 0\n"
            constraints += f"{d} - {b} >= 0\n"
            constraints += f"{d} - {c} >= 0\n"
            self.xor_counter += 1
        elif model == 2:
            constraints += f"{a} + {b} - {c} >= 0\n"
            constraints += f"{a} - {b} + {c} >= 0\n"
            constraints += f"- {a} + {b} + {c} >= 0\n"
        return constraints

    def constraints_by_equality(self, a, b):
        """
        a = b
        """

        constraint = f"{a} - {b} = 0\n"
        return constraint

    def generate_constraints(self, ul="u"):
        """
        Generate the constraints of MILP model
        """

        constraints = ""
        for rn in range(self.nrounds):
            x_in = self.generate_round_x_variables(rn, ul)
            x_out = self.generate_round_x_variables(rn + 1, ul)

            middle_x = self.generate_round_x_variablesL(rn)  # 列混合中引入的中间变量
            x_sr = self.inv_permute_nibbles(x_out)  # 置换层的逆

            for nibble in [0, 1, 2, 3]:  # 取0，4，8，12
                constraints += self.constraints_by_equality(x_in[nibble], x_sr[nibble])  # 第一行

                # constraints += self.constraint_by_trunc_xor(x_sr[nibble], x_sr[nibble + 1], middle_x[nibble])
                constraints += self.constraints_by_equality(x_in[nibble + 4], x_sr[nibble + 4])  # 第二行

                # constraints += self.constraint_by_trunc_xor(x_sr[nibble + 2], x_sr[nibble + 3], middle_x[nibble])
                constraints += self.constraint_by_trunc_linear_xor(x_in[nibble], x_in[nibble + 8],x_sr[nibble + 8])  # 第三行

                constraints += self.constraint_by_trunc_linear_xor(x_in[nibble + 4], x_in[nibble + 12], middle_x[nibble])  # 第四行
                constraints += self.constraint_by_trunc_linear_xor(middle_x[nibble], x_in[nibble], x_sr[nibble+12])

        return constraints

    def declare_binary_vars(self):
        """
        Declare binary variables of MILP model
        """

        self.milp_variables = self.ordered_set(self.milp_variables)
        constraints = "Binary\n"
        constraints += "\n".join(self.milp_variables) + "\n"
        return constraints

    def generate_objective_function(self):
        """
        Generate the objective function of MILP model
        """

        sbox_inputs = []
        for r in range(self.nrounds):
            round_input = self.generate_round_x_variables(r)
            sbox_inputs.extend([round_input[i] for i in range(16)])
        objective = " + ".join(sbox_inputs) + "\n"
        return objective

    def exclude_trivial_solution_linear(self, ul="u"):
        """
        Exclude all-zero solution from the solutions space
        """
        x_0 = self.generate_round_x_variables(0, ul)#self.nrounds
        constraint = " + ".join(x_0) + " >= 1\n"
        return constraint

    #def exclude_trivial_solution_linear(self, rn, ul="u"):
        """
        Exclude all-zero solution from the solutions space
        """
        #for r in range(rn):
            #x_0 = self.generate_round_x_variables(r, ul)#self.nrounds
            #constraint = " + ".join(x_0) + " >= 1\n"
        #return constraint


    def make_model(self):
        """
        Generate the MILP model describing propagation of a truncated linear
        trail through CRAFT block cipher
        """

        lp_contents = f"\\ Truncated linear trail for {self.nrounds} rounds of CRAFT\n"
        lp_contents = "minimize\n"
        lp_contents += self.generate_objective_function()
        lp_contents += "subject to\n"
        lp_contents += self.generate_constraints()
        lp_contents += self.exclude_trivial_solution_linear()
        lp_contents += self.declare_binary_vars()
        lp_contents += "End"
        with open(self.lp_file_name, "w") as lp_file:
            lp_file.write(lp_contents)

    def find_truncated_linear_trail(self):
        """
        Solve the constructed model minimizing the number of active S-boxes
        """

        self.make_model()
        self.milp_model = read(self.lp_file_name)
        #os.remove(self.lp_file_name)#添加此语句lp文件不会输出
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

    """def parse_solver_output(self):

        self.lower_trail = dict()
        
        get_value_str = lambda t: str(int(self.milp_model.getVarByName(t).Xn))
        print("Lower Truncated Trail:\n")
        for r in range(self.nrounds + 1):
            x_name = self.generate_round_x_variables(rn=r, ul="l")
            x_value = ''.join(list(map(get_value_str, x_name)))
            self.lower_trail[f"x_{r}"] = x_value
            print(x_value)
        return self.lower_trail"""

    def parse_solver_output(self):
        '''
        Extract the truncated characteristic from the solver output
        '''


        self.lower_trail = dict()
        #self.middle_part = dict()
        get_value_str = lambda t: str(int(self.milp_model.getVarByName(t).Xn))#t是函数lambda的输入，str(int(self.milp_model.getVarByName(t).Xn))是函数lambda的输出
        get_value_int = lambda t: int(self.milp_model.getVarByName(t).Xn)#self.milp_model.getVarByName(t).Xn表示提取变量t的值
        print("Lower Truncated Trail:\n")
        for r in range(self.nrounds + 1):
            x_name = self.generate_round_x_variables(rn=r, ul="u")
            x_value = ''.join(list(map(get_value_str, x_name)))#map() 会根据提供的函数对指定序列做映射。map(function, iterable, ...)
            self.lower_trail[f"x_{r}"] = x_value
            print(x_value)
        print("\n%s\n%s" % ("#" * 16, "#" * 16))

        return self.lower_trail


if __name__ == "__main__":
    nrounds = 2
    CRAFT_upper = WordCRAFTL(nrounds=nrounds)
    CRAFT_upper.find_truncated_linear_trail()
    CRAFT_upper.parse_solver_output()