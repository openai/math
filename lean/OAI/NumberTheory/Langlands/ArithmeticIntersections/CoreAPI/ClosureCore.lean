module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.CoreAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureGerm
import OAI.NumberTheory.Langlands.ArithmeticIntersections.CoreOps

/-!
Proof closure target: CoreAPI.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

theorem CoreAPI.proved : CoreAPI := by
  let := GermExactAPI.proved
  exact CoreAPI.of_germ

end OAI.NumberTheory.Langlands.ArithmeticIntersections
