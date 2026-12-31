module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TrimClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LiftAPI.LiftClosure

/-! # DiagonalAPI closure -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

public theorem DiagonalAPI.proved : DiagonalAPI := by
  have := LiftAPI.proved
  exact diagonalAPI

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
