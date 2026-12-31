module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Lift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LiftProof
import OAI.CategoryTheory.Langlands.TensorResolveClosure

/-! # Lifting theorem (closed) -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open CategoryTheory.Langlands

public theorem LiftAPI.proved : LiftAPI := by
  have := tensorResolveAPI
  exact liftAPI

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
