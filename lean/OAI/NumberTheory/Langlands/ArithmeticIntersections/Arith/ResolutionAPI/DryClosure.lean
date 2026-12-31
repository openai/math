module

public import OAI.NumberTheory.Langlands.ResolutionResolution
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DryProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LineClosure

/-! Closure module, algebraic resolution. -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

public theorem ResolutionAPI.proved_false : ResolutionAPI false := by
  exact @dryProof LineResolutionAPI.proved

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
