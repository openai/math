module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SharpAPI

import OAI.NumberTheory.Langlands.ArithmeticIntersections.SharpProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.CoreAPI.ClosureCore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureGerm
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tests

/-!
Proof closure target: SharpAPI.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

theorem SharpAPI.proved : SharpAPI := by
  let := CoreAPI.proved
  let := GermAPI.proved
  let := SuccessiveAPI.proved
  let := UpperAPI.proved
  exact SharpAPI.of_tests

end OAI.NumberTheory.Langlands.ArithmeticIntersections
