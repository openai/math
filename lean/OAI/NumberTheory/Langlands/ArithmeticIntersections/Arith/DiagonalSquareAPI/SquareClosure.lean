module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalSquareAPI.SquareAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Square.SquareProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.InducedAPI.InducedClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TrimIsoAPI.TrimIsoClosure

/-! # Closure: DiagonalSquareAPI -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

theorem DiagonalSquareAPI.proved : DiagonalSquareAPI := by
  exact @Square.diagonalSquareAPI InducedAPI.proved TrimIsoAPI.proved

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
