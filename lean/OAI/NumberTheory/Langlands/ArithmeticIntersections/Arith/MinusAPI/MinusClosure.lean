module

public import OAI.NumberTheory.Langlands.ResolutionMinus
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MinusProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LineClosure

/-! Closure module, minus resolution. -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

public theorem MinusAPI.proved : MinusAPI := by
  exact @minusProof LineResolutionAPI.proved

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
