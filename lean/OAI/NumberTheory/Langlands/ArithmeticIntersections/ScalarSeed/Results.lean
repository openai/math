module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScalarSeed.Assembly
import OAI.Combinatorics.Langlands.Crossing.Transfer
import OAI.Probability.Langlands.WeightedSep.Results

/-!
# Scalar seed closure
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ScalarSeed

open Combinatorics.Langlands Probability.Langlands

theorem results : Results :=
  results_of Crossing.twoOrders WeightedSep.results

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ScalarSeed
