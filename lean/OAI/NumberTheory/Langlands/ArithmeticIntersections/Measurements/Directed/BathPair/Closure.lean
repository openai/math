module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.BathPair.Formula
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopeTensor.EvalProfileTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.BathPair.Lower
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction.Closure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.ScrollClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PairDissociation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Band
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalSingularClosure
import OAI.NumberTheory.Langlands.SingularClosure

/-!
# Pair price formula
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.BathPair

open Arith MeasureTheory Filter
open scoped Ac NNReal _root_.Topology

/-- Bath-test characterization by upper and lower inequalities.
-/
theorem pairFormula (R : Arith) [Compatible R] (v : R.Place) :
    letI := SlopeTensor.proved R
    PairFormula R := by
  let := SlopeTensor.proved R
  let := bandAPI R
  exact formula Junction.duelTheorem stablePriceTheorem v

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.BathPair
