module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Unique
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UniqueProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SquareProof

/-! Closure of transformation lifting. -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

public theorem BasedUniqueAPI.proved : BasedUniqueAPI := by
  have := SquareAPI.proved
  exact basedUniqueAPI

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
