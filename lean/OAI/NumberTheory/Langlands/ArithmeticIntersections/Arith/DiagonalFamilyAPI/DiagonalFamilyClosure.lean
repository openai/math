module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalFamily
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TrimClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LiftAPI.LiftClosure

/-! # DiagonalFamilyAPI closure -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

public theorem DiagonalFamilyAPI.proved : DiagonalFamilyAPI := by
  have := LiftAPI.proved
  exact diagonalFamilyAPI

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
