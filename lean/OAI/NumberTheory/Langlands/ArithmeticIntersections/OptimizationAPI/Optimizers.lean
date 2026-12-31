module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Proxy
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChargeTensorClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tests
import OAI.NumberTheory.Langlands.ArithmeticIntersections.CoreAPI.ClosureCore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureGerm

/-!
Proof closure target: OptimizationAPI.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

theorem OptimizationAPI.proved : OptimizationAPI := by
  let := UpperAPI.proved
  let := CoreAPI.proved
  let := SuccessiveAPI.proved
  let := GermAPI.proved
  let := Arith.ChargeTensorAPI.proved
  exact OptimizationAPI.of_inputs

end OAI.NumberTheory.Langlands.ArithmeticIntersections
