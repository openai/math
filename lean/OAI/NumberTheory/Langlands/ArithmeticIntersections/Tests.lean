module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SuccessiveAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.FocusSlopeAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.FiniteTestAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.UpperAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Successive
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Slope
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureGerm
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Excess

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Upper
import OAI.NumberTheory.Langlands.ArithmeticIntersections.CoreAPI.ClosureCore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChargeTensorClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationClosure

/-!
Proof closure targets: SuccessiveAPI, FocusSlopeAPI, FiniteTestAPI.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

theorem SuccessiveAPI.proved : SuccessiveAPI := by
  let := GermAPI.proved
  let := Arith.EvalRank.proved
  exact SuccessiveAPI.of_input (fun _ => inferInstance)

theorem FocusSlopeAPI.proved : FocusSlopeAPI := by
  let := GermAPI.proved
  let := Arith.EvalRank.proved
  let := SuccessiveAPI.proved
  exact FocusSlopeAPI.of_input (fun _ => inferInstance)

theorem UpperAPI.proved : UpperAPI := by
  let := GermAPI.proved
  let := Arith.EvalRank.proved
  let := SuccessiveAPI.proved
  let := CoreAPI.proved
  let := FocusSlopeAPI.proved
  let := Arith.ChargeTensorAPI.proved
  let := Arith.DeviationAPI.proof
  exact UpperAPI.of_tests (fun _ _ => inferInstance)

theorem FiniteTestAPI.proved : FiniteTestAPI := by
  let := GermAPI.proved
  let := SuccessiveAPI.proved
  let := CoreAPI.proved
  let := UpperAPI.proved
  exact FiniteTestAPI.of_upper

end OAI.NumberTheory.Langlands.ArithmeticIntersections
