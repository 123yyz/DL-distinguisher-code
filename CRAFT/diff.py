#!/usr/env/bin python3
# -*- coding: UTF-8 -*-


from argparse import ArgumentParser, RawTextHelpFormatter
import yaml
import time
from gurobipy import *
#from gurobipy import read
#from gurobipy import GRB
import math
import os
#from copy import deepcopy

"""
Modeling the differential analysis of CRAFT by MILP
This tool can:
 - find the best differential trail
 - find multiple differential trails
 - compute the differential probability taking the clustering effect into account
"""


class Diff:
    '''
    Convert the differential analysis of SKINNY to an MILP problem
    '''

    diff_count = 0

    def __init__(self, params) -> None:
        Diff.diff_count += 1
        self.nrounds = params['nrounds']
        self.time_limit = params['timelimit']
        self.start_weight = params['startweight']
        self.end_weight = params['endweight']
        self.fixed_variables = params['fixedVariables']
        self.mode = params['mode']
        self.number_of_trails = params["numberoftrails"]
        self.cellsize = params['cellsize']
        self.cellsize = 4
        self.eps = 1e-2

        self.permuteation = [0xf, 0xc, 0xd, 0xe, 0xa, 0x9, 0x8, 0xb, 0x6, 0x5, 0x4, 0x7, 0x1, 0x2, 0x3, 0x0]
        self.lp_file_name = f"CRAFT_{self.cellsize * 16}_{self.nrounds}r.lp"
        self.result_file_name = f"result_{self.cellsize * 16}_{self.nrounds}r.txt"
        self.milp_variables = []

        self.accuracy_threshold = 7
        self.total_weight = None
        self.big_m = 2 * 8
        self.obj_func = ''

        # Precomputed constraints for the 4-bit S-box
        # a0, b0: msb
        # a3, b4: lsb
        # p0 + p1 + p2
        self.sbox_inequalties_4bit = ["- a2 + a3 + b1 - b2 - p0 >= -2",
                                        "a1 - a2 - b2 + b3 - p0 >= -2",
                                        "a0 + a1 + a2 - b0 - b3 >= -1",
                                        "- a0 - a3 + b0 + b1 + b2 >= -1",
                                        "a0 + a2 + a3 - b0 -b1 >= -1",
                                        "- a0 - a1 + b0 + b2 + b3 >= -1",
                                        "a1 - a2 + b1 - b2 - p0 >= -2",
                                        "- a2 + a3 - b2 + b3 - p0 >= -2",
                                        "- a1 - a3 - b1 - b3 - p0 >= -4",
                                        "a2 - b0 - b1 - b3 >= -2",
                                        "- a0 - a1 - a3 + b2 >= -2",
                                        "p1 - p2 >= 0",
                                        "- p0 + p2 >= 0",
                                        "- b2 + p2 >= 0",
                                        "a1 - a3 + b2 + p0 >= 0",
                                        "a2 - b1 + b3 + p0 >= 0",
                                        "- b0 + p2 >= 0",
                                        "b1 - b2 + b3 - p0 >= -1",
                                        "a2 + b2 - b3 + p0 >= 0",
                                        "- a1 + a3 + b2 + p0 >= 0",
                                        "- a0 + b2 + b3 + p0 >= 0",
                                        "- a1 - a3 + b0 + b3 + p0 >= -1",
                                        "- a2 + p2 >= 0",
                                        "a1 + a3 + b1 + b2 + b3 - p1 >= 0",
                                        "a1 + a2 + a3 + p0 - p2 >= 0",
                                        "- a1 + a3 - b1 - b3 + p0 >= -2",
                                        "a2 + b1 - b3 + p0 >= 0",
                                        "a1 + a3 - b1 - b3 - p0 >= -2",
                                        "- a1 - a3 + b1 - b3 + p0 >= -2",
                                        "- a0 + a3 + b1 - b3 + p0 >= -1",
                                        "a0 - a2 - b0 - b2 + p0 >= -2",
                                        "a1 - a3 - b1 - b3 + p0 >= -2",
                                        "- a2 + b0 - b1 - b2 - b3 + p0 >= -3",
                                        "a1 - a2 + b0 + b1 - b2 >= -1",
                                        "- a2 + a3 + b0 - b1 + b2 - p0 >= -2",
                                        "a1 - a2 + b1 + b2 - b3 - p0 >= -2",
                                        "a2 - b1 - b2 - b3 - p0 >= -3",
                                        "b0 + b1 + b3 - p0 >= 0",
                                        "a0 + a1 + a3 - p0 >= 0",
                                        "- a1 - a2 - a3 + b2 - p0 >= -3",
                                        "- a0 + a1 - a3 - b1 - b2 + b3 >= -3",
                                        "a1 + a3 - b1 - b2 + b3 + p0 >= -1",
                                        "- a1 - a2 + a3 + b0 + b3 >= -1",
                                        "- a1 + a3 - b0 + b1 + p0 >= -1",
                                        "a1 - a3  - b0 + b3 + p0 >= -1",
                                        "- a2 + a3 - b0 + b1 - b3 - p0 >= -3",
                                        "a1 - a2  - b0 - b1 + b3 - p0 >= -3",
                                        "- a3 - b0 - b1 + b3 + p0 >= -2",
                                        "a0 - a1 + a2 - b2 + b3 - p0 >= -2",
                                        "a0 + a2 - a3 + b1 - b2 - p0 >= -2",
                                        "- a1 - a3 + b1 + b2 + b3 >= -1",
                                        "a0 + a1 - b1 - b3 + p0 >= -1",
                                        "- a0 - a1 + a2 + a3 + b0 + b1 - p0 >= -2",
                                        "a0 + a2 + a3 - b0 + b2 - b3 >= -1",
                                        "a0 + a1 + a2 - b0 - b1 + b2 >= -1",
                                        "- a0 + a2 - a3 + b0 + b2 + b3 >= -1",
                                        "-a0 - a1 + a3 + b1 - b2 - b3 >= -3"]


    #@staticmethod
    def ordered_set(self, seq):
        """
        This method eliminates duplicated elements in a given list,
        and returns a list in which each elements appears only once
        """

        seen = set()
        seen_add = seen.add
        return [x for x in seq if not (x in seen or seen_add(x))]

    @staticmethod
    def flatten_state(state_array):
        '''
        Get a state array and output a flatten list
        '''

        flat_list = []
        for cell_number in range(len(state_array)):
            for bit_number in range(len(state_array[0])):
                flat_list.append(state_array[cell_number][bit_number])
        return flat_list

    def create_state_variables(self, r, s):
        '''
        Generate the state variables
        '''

        array = [['' for _ in range(0, self.cellsize)] for _ in range(0, 16)]#16个4比特，共64比特
        for i in range(0, 16):
            for j in range(0, self.cellsize):
                array[i][j] = f"{s}_{r}_{i}_{j}"
                self.milp_variables.append(array[i][j])
        return array




    def generate_round_pr_variables(self,rn):
        """
        Generate the variables encoding the probability of S-boxes
        """

        pr = [[f"pr_{rn}_{nibble}_{bit}" for bit in range(3)] for nibble in range(16)]
        self.milp_variables.extend(self.flatten_state(pr))
        return pr

    def equality(self, a, b):
        '''
        Generate the MILP constraints modeling the equality of two bits
        '''

        constraints = f"{a} - {b} = 0\n"
        return constraints

    def nibble_equality(self, a, b):
        '''
        Generate the MILP constraints modeling the equality of two nibbles
        '''

        constraints = ""
        for bit in range(4):
            constraints += f"{a[bit]} - {b[bit]} = 0\n"
        return constraints

    def xor(self, a, b, c):
        '''
        Generate the constraints of a binary XOR
        a xor b = c can be modeled with 4 inequalities (without definition of dummy variable) by removing all impossible vectors (a, b, c)
        '''

        constraints = ""
        constraints += f"{a} + {b} - {c} >= 0\n"
        constraints += f"{a} - {b} + {c} >= 0\n"
        constraints += f"-1 {a} + {b} + {c} >= 0\n"
        constraints += f"-1 {a} - {b} - {c} >= -2\n"
        return constraints

    def nibble_xor(self, a, b, c):
        """
        Generate constraints for XOR of nibbles
        """

        constraints = ""
        for bit in range(4):
            constraints += self.xor(a[bit], b[bit], c[bit])
        return constraints

    def xor3(self, b, a2, a1, a0):
        '''
        Generate the constraints of a three-input XOR  (b = a0 xor a1 xor a2)，因为列混合中涉及到三个输入的异或
        b - a2 - a1 - a0 >= -2
        - b + a2 - a1 - a0 >= -2
        - b - a2 + a1 - a0 >= -2
        b + a2 + a1 - a0 >= 0
        - b - a2 - a1 + a0 >= -2
        b + a2 - a1 + a0 >= 0
        b - a2 + a1 + a0 >= 0
        - b + a2 + a1 + a0 >= 0
        The above inequalities are derived with QuineMcCluskey algorithm
        '''

        constraints = ""
        constraints += f"{b} - {a2} - {a1} - {a0} >= -2\n"
        constraints += f"-1 {b} + {a2} - {a1} - {a0} >= -2\n"
        constraints += f"-1 {b} - {a2} + {a1} - {a0} >= -2\n"
        constraints += f"{b} + {a2} + {a1} - {a0} >= 0\n"
        constraints += f"-1 {b} - {a2} - {a1} + {a0} >= -2\n"
        constraints += f"{b} + {a2} - {a1} + {a0} >= 0\n"
        constraints += f"{b} - {a2} + {a1} + {a0} >= 0\n"
        constraints += f"-1 {b} + {a2} + {a1} + {a0} >= 0\n"
        return constraints

    def nibble_xor3(self, b, a2, a1, a0):
        """
        Generate constraints for XOR of nibbles
        """

        constraints = ""
        for bit in range(4):
            constraints += self.xor3(b[bit], a2[bit], a1[bit], a0[bit])
        return constraints

    def mix_columns(self, a, b):
        '''
        Model the MixColumns
        '''

        constraints = ""
        for nibble in [0,1,2,3]:#每一行有四个4比特
            constraints += self.nibble_xor3(b[nibble], a[nibble + 0],a[nibble + 8], a[nibble + 12])#列混合第一行的计算
            constraints += self.nibble_xor(a[nibble+4],a[nibble + 12],b[nibble + 4])#列混合第二行的计算
            constraints += self.nibble_equality(b[nibble + 8], a[nibble + 8])#列混合第三行的计算
            constraints += self.nibble_equality(b[nibble + 12], a[nibble + 12])#列混合第四行的计算
        return constraints

    def subcells_4bit(self, di, do, pr):
        """
        Generate constraints modeling the DDT of S-box

        :param str[4] di: input difference
        :param str[4] do: output difference
        :param str[3] pr: probability of (di --> do) such that
                          hamming_weight(pr) = -log2(pr(di --> do))
        :return constraints encoding the DDT of S-box:
        :rtype str:
        """

        constraints = ""
        for ineq in self.sbox_inequalties_4bit:
            temp = ineq
            for i in range(4):
                temp = temp.replace(f"a{i}", di[i])
            for i in range(4):
                temp = temp.replace(f"b{i}", do[i])
            for i in range(3):
                temp = temp.replace(f"p{i}", pr[i])
            constraints += temp + "\n"
        return constraints

    def create_objective_function(self):
        '''
        Create the objective function
        '''

        objective_function = "minimize\n"
        weight = []
        for r in range(self.nrounds):
            weight += self.flatten_state(self.generate_round_pr_variables(rn=r))
        weight = " + ".join(weight)
        objective_function += weight + "\n"
        return objective_function

    def shift_rows(self, state):
        '''
        ShiftRows
        This function does not generate MILP constraints
        '''

        temp = [0] * 16
        for i in range(16):
            temp[i] = state[self.permuteation[i]]
        return temp

    def generate_constraints(self):
        """
        Generate the constraints describing the propagation
        of differential trails through a reduced-round SKINNY
        """

        constraints = "subject to\n"
        for rn in range(self.nrounds):
            x_in = self.create_state_variables(rn, 'x')#每轮输入
            pr = self.generate_round_pr_variables(rn)#概率的权重变量
            y_s = self.create_state_variables(rn, 'y')#每轮列混合的输出
            y_sr = self.shift_rows(y_s)#置换后的变量
            x_out = self.create_state_variables(rn + 1, 'x')#每轮的输出变量，即下一轮的输入
            constraints += self.mix_columns(x_in, y_s)
            for nibble in range(16):
                constraints += self.subcells_4bit(di=y_sr[nibble], do=x_out[nibble], pr=pr[nibble])



        return constraints

    def declare_variables_type(self):
        '''
        Specifying variables' type in the LP file
        '''

        self.milp_variables = self.ordered_set(self.milp_variables)
        constraints = "Binary\n"
        constraints += "\n".join(self.milp_variables) + "\n"
        return constraints

    def exclude_trivial_trail(self):
        """
        Exclude all-zero solution from the solution space
        """
        lp_contents = ""
        input_diff = self.flatten_state(self.create_state_variables(0, 'x'))
        input_diff = " + ".join(input_diff)
        constraint = f"{input_diff} >= 1\n"
        return constraint

    #def exclude_trivial_trail3(self):
        """
        Exclude all-zero solution from the solution space
        """
        #lp_contents = ""
        #input_diff = self.flatten_state(self.create_state_variables(self.nrounds, 'x'))
        #input_diff = " + ".join(input_diff)
        #constraint = f"{input_diff} <= 3\n"
        #return constraint

    def declare_fixed_variables(self):
        lp_contents = ""
        for cond in self.fixed_variables.items():
            var = cond[0]
            val = cond[1]
            var = var.split('_')
            if len(var) == 2:
                state_vars = self.create_state_variables(var[1], var[0])
                state_vars = self.flatten_state(state_vars)
                if "X" not in val:
                    state_values = list(bin(int(val, 16))[2:].zfill(self.cellsize * 16))
                    for i in range(self.cellsize * 16):
                        lp_contents += f"{state_vars[i]} = {state_values[i]}\n"
                else:
                    fixed_positions = [i for i in range(len(val)) if val[i] != "X"]
                    for i in fixed_positions:
                        cell_value = list(bin(int(val[i], 16))[2:].zfill(self.cellsize))
                        for j in range(self.cellsize):
                            lp_contents += f"{state_vars[i * self.cellsize + j]} = {cell_value[j]}\n"

            elif len(var) == 3:
                state_vars = [f"{var[0]}_{var[1]}_{var[2]}_{i}" for i in range(self.cellsize)]
                if val != "Y":
                    state_values = list(bin(int(val, 16))[2:].zfill(self.cellsize))
                    for i in range(self.cellsize):
                        lp_contents += f"{state_vars[i]} = {state_values[i]}\n"
                elif val == "Y":
                    lp_contents += " + ".join(state_vars) + " >= 1\n"
            elif len(var) == 4:
                lp_contents += f"{cond[0]} = {cond[1]}\n"
        return lp_contents


    def make_model(self):
        '''
        Generate the MILP model of CRAFT for differential cryptanalysis
        '''

        lp_contents = "\\ Differential attack on {} rounds of CRAFT\n".format(self.nrounds)
        lp_contents = self.create_objective_function()
        lp_contents += self.generate_constraints()
        lp_contents += self.exclude_trivial_trail()
        #lp_contents += self.exclude_trivial_trail3()
        lp_contents += self.declare_fixed_variables()
        lp_contents += self.declare_variables_type()
        lp_contents += "end"
        with open(self.lp_file_name, "w") as lp_file:
            lp_file.write(lp_contents)

    def exclude_the_previous_sol(self):
        '''
        Let x{S} be the binary variables. Suppose you have a binary solution x* in available from the most recent optimization.
        Let N be the subset of S such that x*[n] = 1 for all n in N
        Then, add the following constraint:
        sum{n in N} x[n] - sum{s in S-N} x[s] <= |N|-1
        '''

        all_vars = self.model.getVars()
        nonzero_vars = [v for v in all_vars if v.x == 1]
        zero_vars = [v for v in all_vars if v.x == 0]
        support = len(nonzero_vars)
        first_term = sum(nonzero_vars)
        second_term = sum(zero_vars)
        lhs = first_term - second_term
        self.model.addConstr(lhs <= support - 1)

    def solve(self):
        output = None
        self.milp_model = read(self.lp_file_name)
        os.remove(self.lp_file_name)
        if self.mode == 0:
            output = self.find_characteristic()
        elif self.mode == 1:
            output = self.find_multiple_characteristics(self.number_of_trails)
        elif self.mode == 2:
            output = self.compute_differential_effect()
            # self.compute_differential_effect_classic_method()
        else:
            print('Enter a number in [0, 1, 2], for the mode parameter please!')
        return output

    def parse_solver_output(self):#????????????
        '''
        Extract the differential characteristic from the solver output
        '''
        get_bit_value = lambda t: str(int(self.milp_model.getVarByName(t).Xn))
        characteristic = dict()
        for r in range(self.nrounds + 1):
            x = self.flatten_state(self.create_state_variables(r, 'x'))
            x_value = hex(int('0b' + ''.join(list(map(lambda t: str(int(self.milp_model.getVarByName(t).X)), x))), 2))[
                      2:].zfill(self.cellsize * 4)
            characteristic['x_' + str(r)] = x_value

        for r in range(self.nrounds):#这里加了1
            #get_bit_value = lambda t: str(int(self.milp_model.getVarByName(t).Xn))
            #y = self.flatten_state(self.create_state_variables(r, 'y'))
            #y_value = hex(int('0b' + ''.join(list(map(lambda t: str(int(self.milp_model.getVarByName(t).X)), y))), 2))[2:].zfill(self.cellsize * 4)
            #characteristic['y_' + str(r)] = y_value
            round_probability = 0
            for nibble in range(16):
                round_probability += sum([int(self.milp_model.getVarByName(f"pr_{r}_{nibble}_{bit}").Xn) for bit in range(3)])
                characteristic[f"pr_{r}"] = f"-{round_probability}"
            characteristic['pr_' + str(r)] = '-' + str(round_probability)
        characteristic["total_weight"] = "%0.02f" % self.total_weight
        characteristic["nrounds"] = self.nrounds
        return characteristic

    def print_trail(self, diff_trail):
        '''
        Print out the obtained differential trail
        '''


        #header = ['x', 'y', 'pr']这里
        header = ['x', 'pr']

        # Print everything
        diff_trail_values = map(str, diff_trail.values())
        col_width = max(len(s) for s in diff_trail_values) + 2
        header_str = "Rounds\t"
        data_str = ""
        current_row = 0
        for entry in header[0:-2]:
            header_str += entry.ljust(col_width)
        header_str += header[-2].ljust(col_width)
        #header_str += header[-2].ljust(col_width // 2)
        header_str += header[-1].ljust(7)
        for r in range(diff_trail["nrounds"] + 1):
            data_str += str(current_row) + '\t'
            data_str += diff_trail.get(f"x_{r}", 'none').ljust(col_width)
            #data_str += diff_trail.get(f"y_{r}", 'none').ljust(col_width)这里
            #data_str += diff_trail.get('z_' + str(r), 'none').ljust(col_width)
            #data_str += diff_trail.get(f"pr_{r}", 'none').ljust(7)
            data_str += diff_trail.get(f"pr_{r}", 'none').ljust(col_width)
            data_str += '\n'
            current_row += 1
        print(header_str)
        print("-" * len(header_str))
        print(data_str)
        total_weight = diff_trail["total_weight"]
        print(f"Weight: " + '-' + str(total_weight))#self.total_weight
        return

    def find_characteristic(self):
        '''
        Find the best differential trail under the given constraints, e.g., satisfying an activeness pattern
        '''

        diff_trail = None
        self.milp_model.Params.OutputFlag = False
        if self.time_limit != None:
            self.milp_model.Params.TIME_LIMIT = self.time_limit
        obj = self.milp_model.getObjective()
        # Consider the start_weight
        if self.start_weight != None:
            self.milp_model.addConstr(obj >= self.start_weight, 'start_weight_constraint')
        time_start = time.time()
        # m.setParam(GRB.Param.Threads, 16)
        self.milp_model.optimize()
        # Gurobi syntax: m.Status == 2 represents the model is feasible.
        if (self.milp_model.Status == GRB.OPTIMAL or self.milp_model.Status == GRB.TIME_LIMIT or self.milp_model.Status == GRB.INTERRUPTED):
            self.total_weight = self.milp_model.objVal
            print(f"\nThe probability of the best differential characteristic: 2^-({self.total_weight})")
            print("\nDifferential trail:\n")
            diff_trail = self.parse_solver_output()
            self.print_trail(diff_trail=diff_trail)
        # Gurobi syntax: m.Status == 3 represents the model is infeasible. (GRB.Status.INFEASIBLE)
        elif self.milp_model.Status == GRB.INFEASIBLE:
            print("The model is infeasible!")
        else:
            print("Unknown error!")
        elapsed_time = time.time() - time_start
        print("Time used: %0.02f" % elapsed_time)
        return diff_trail

    def find_multiple_characteristics(self):
        '''
        Find multiple differential trails for the given number of rounds (and the given fixed input/output differences)
        '''

        status = False
        if self.time_limit != -1:
            self.model.Params.TIME_LIMIT = self.time_limit
        # m.setParam(GRB.Param.Threads, 16)
        obj = self.model.getObjective()
        # Consider the start_weight
        if self.start_weight != None:
            self.model.addConstr(obj >= self.start_weight, 'start_weight_constraint')
        self.model.Params.OutputFlag = False
        # You can use the PoolSearchMode parameter to control the approach used to find solutions. In its default setting (0), the MIP search simply aims to find one optimal solution. Setting the parameter
        # to 1 causes the MIP search to expend additional effort to find more solutions, but in a non-systematic way.
        # You will get more solutions, but not necessarily the best solutions. Setting the parameter to 2 causes the MIP to do a systematic search for the n best solutions. For both non-default settings,
        # the PoolSolutions parameter sets the target for the number of solutions to find.
        self.model.Params.PoolSearchMode = 2
        self.model.Params.PoolSolutions = 10
        time_start = time.time()
        self.model.optimize()
        if (
                self.model.Status == GRB.OPTIMAL or self.model.Status == GRB.TIME_LIMIT or self.model.Status == GRB.INTERRUPTED):
            status = True
            # First Method:
            number_of_trails = 10
            for sol_number in range(number_of_trails):
                if (self.model.Status == GRB.OPTIMAL):
                    self.total_weight = self.model.PoolObjVal
                    diff_trail = self.parse_solver_output()
                    self.print_trail(diff_trail)
                elif (self.model.Status == GRB.TIME_LIMIT or self.model.Status == GRB.INTERRUPTED):
                    self.total_weight = self.model.PoolObjVal
                    diff_trail = self.parse_solver_output()
                    self.print_trail(diff_trail)
                    break
                else:
                    break
                self.exclude_the_previous_sol()
                self.model.optimize()
            # Second Method:
            # number_of_trails = self.model.SolCount
            # for sol_number in range(number_of_trails):
            #     self.model.Params.SolutionNumber = sol_number
            #     # PoolObjVal : This attribute is used to query the objective value of the <span>$</span>k<span>$</span>-th solution stored in the pool of feasible solutions found so far for the problem
            #     self.total_weight = self.model.PoolObjVal
            #     diff_trail = self.parse_solver_output()
            #     self.print_trail(diff_trail)
        elif self.model.Status == GRB.INFEASIBLE:
            print("The model is infeasible!")
        else:
            print("Unknown error!")
        time_end = time.time()
        print("Time used = {:0.02f}".format(time_end - time_start))
        return status

    def compute_differential_effect(self, log=1):
        '''
        Compute the differential effect for a given input/output differences

        Some general information about Gurobi:

        PoolSolutions: It controls the size of the solution pool. Changing this parameter won't affect the number of solutions that are found -
        it simply determines how many of those are retained

        You can use the PoolSearchMode parameter to control the approach used to find solutions. In its default setting (0), the MIP search simply aims to find one optimal solution.
        Setting the parameter to 2 causes the MIP to do a systematic search for the n best solutions. With a setting of 2, it will find the n best solutions,
        where n is determined by the value of the PoolSolutions parameter

        SolCount: Number of solutions found during the most recent optimization.

        Model status:
        LOADED	1	Model is loaded, but no solution information is available.
        OPTIMAL	2	Model was solved to optimality (subject to tolerances), and an optimal solution is available.
        INFEASIBLE	3	Model was proven to be infeasible.
        '''

        if self.time_limit != None:
            self.milp_model.Params.TIME_LIMIT = self.time_limit
        # self.milp_model.Params.PreSolve = 0 # Activating this flag causes the performance to be decreased, but the accuracy will be increased
        self.milp_model.Params.PoolSearchMode = 2
        self.milp_model.Params.PoolSolutions = 1
        self.milp_model.Params.OutputFlag = False

        self.milp_model.printStats()

        # Consider the start_weight
        obj = self.milp_model.getObjective()
        if self.start_weight != None:
            self.milp_model.addConstr(obj >= self.start_weight, 'start_weight_constraint')
        time_start = time.time()
        self.milp_model.optimize()
        current_probability = 0
        if (self.milp_model.Status == GRB.OPTIMAL):
            self.total_weight = self.milp_model.objVal
            diff_prob = 0
            print('\n')
            while (self.milp_model.Status == GRB.OPTIMAL and self.total_weight <= self.end_weight):
                self.total_weight = self.milp_model.PoolObjVal
                self.milp_model.Params.PoolSolutions = 2000000000  # GRB.MAXINT
                temp_constraint = self.milp_model.addConstr(obj == self.total_weight, name='temp_constraint')
                # self.milp_model.Params.PoolGap = 0
                # self.milp_model.Params.PreSolve = 0
                # self.milp_model.printStats()
                self.milp_model.update()
                self.milp_model.optimize()
                diff_prob += math.pow(2, -self.total_weight) * self.milp_model.SolCount
                print(f"Current weight: {self.total_weight}")
                print(f"Number of trails: {self.milp_model.SolCount}")
                current_probability = math.log(diff_prob, 2)
                print(f"\tCurrent Probability: 2^({current_probability})")
                elapsed_time = time.time() - time_start
                print("Time used = %0.04f seconds\n" % elapsed_time)
                self.milp_model.remove(temp_constraint)
                self.milp_model.Params.PoolSolutions = 1
                self.milp_model.addConstr(obj >= (self.total_weight + self.eps), name='temp_cond')
                # self.milp_model.Params.PreSolve = 0
                self.milp_model.optimize()
        elif (self.milp_model.Status == GRB.INFEASIBLE):
            print("The model is infeasible!")
        else:
            print("Unknown Error!")
        return current_probability

    def compute_differential_effect_classic_method(self):
        """
        Compute differential effect by enumerating all possible differential trails
        """
        if self.time_limit != None:
            self.milp_model.Params.TIME_LIMIT = self.time_limit
        self.milp_model.Params.OutputFlag = False
        # self.milp_model.printStats()
        # Consider the start_weight
        obj = self.milp_model.getObjective()
        if self.start_weight != None:
            self.milp_model.addConstr(obj >= self.start_weight, 'start_weight_constraint')
        time_start = time.time()
        self.milp_model.optimize()
        # self.milp_model.Params.Quad = 1
        sol_dict = dict()
        if (self.milp_model.Status == GRB.OPTIMAL):
            self.total_weight = self.milp_model.objVal
            diff_prob = 0
            print('\n')
            while (self.milp_model.Status == GRB.OPTIMAL and self.total_weight <= self.end_weight):
                self.total_weight = self.milp_model.objVal
                diff_prob += math.pow(2, -self.total_weight)
                total_weight_st = 'ntrails_%0.2f' % self.total_weight
                sol_dict[total_weight_st] = sol_dict.get(total_weight_st, 0) + 1
                print('Current weight: %s' % str(self.total_weight))
                print('Number of trails: %d' % sol_dict[total_weight_st])
                print('\tCurrent Probability: 2^(' + str(math.log(diff_prob, 2)) + ')')
                time_end = time.time()
                print('Time used = %0.4f seconds\n' % (time_end - time_start))
                self.exclude_the_previous_sol()
                self.milp_model.optimize()
        elif (self.milp_model.Status == GRB.INFEASIBLE):
            print('The model is infeasible!')
        else:
            print('Unknown Error!')

def loadparameters(args):
    '''
    Extract parameters from the argument list and input file
    '''

    # Load default values
    params = {"nrounds": 2,
              "cellsize": 4,
              "mode": 0,
              "startweight": 0,
              "endweight": 128,
              "timelimit": 3600,#-1,
              "numberoftrails": 1,
              "fixedVariables": {}
              }

    # Check if there is an input file specified
    if args.inputfile:
        with open(args.inputfile[0], 'r') as input_file:
            doc = yaml.load(input_file, Loader=yaml.FullLoader)
            params.update(doc)
            if "fixedVariables" in doc:
                fixed_vars = {}
                for variable in doc["fixedVariables"]:
                    fixed_vars = dict(list(fixed_vars.items()) +
                                      list(variable.items()))
                params["fixedVariables"] = fixed_vars

    # Override parameters if they are set on command line
    if args.nrounds:
        params["nrounds"] = args.rounds[0]


    if args.startweight:
        params["startweight"] = args.sweight[0]

    if args.endweight:
        params["endweight"] = args.endweight[0]

    if args.mode:
        params["mode"] = args.mode[0]

    if args.timelimit:
        params["timelimit"] = args.timelimit[0]

    if args.numberoftrails:
        params["numberoftrails"] = args.numberoftrails[0]

    return params


def main():
    '''
    Parse the arguments and start the request functionality with the provided
    parameters.
    '''
    parser = ArgumentParser(description="This tool finds the best differential"
                                        "trail in a cryptographic primitive"
                                        "using Gurobi",
                            formatter_class=RawTextHelpFormatter)

    parser.add_argument('--startweight', nargs=1, type=int,
                        help="Starting weight for the trail search.")
    parser.add_argument('--endweight', nargs=1, type=int,
                        help="Stop search after reaching endweight.")
    parser.add_argument('--nrounds', nargs=1, type=int,
                        help="The number of rounds for the cipher")
    parser.add_argument('--mode', nargs=1, type=int,
                        choices=[0, 1], help=
                        "0 = search characteristic for fixed round\n"
                        "1 = determine the probability of the differential\n")
    parser.add_argument('--timelimit', nargs=1, type=int,
                        help="Set a timelimit for the search in seconds.")
    parser.add_argument('--inputfile', nargs=1, help="Use an yaml input file to"
                                                     "read the parameters.")
    parser.add_argument('--numberoftrails', nargs=1, type=int,
                        help="Number of trails.")

    # Parse command line arguments and construct parameter list
    args = parser.parse_args()
    params = loadparameters(args)
    CRAFT = Diff(params)
    CRAFT.make_model()
    CRAFT.solve()


if __name__ == "__main__":
    main()