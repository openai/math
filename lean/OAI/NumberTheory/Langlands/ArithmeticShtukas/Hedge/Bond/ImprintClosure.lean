module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge.Imprint
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge.ImprintAssembly
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpCylClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCompact.Compact
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSpectrum
import OAI.NumberTheory.Langlands.FundamentalCurve.EvalGapKit

/-! Closure for Imprint. -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge
open ArithmeticIntersections Arith FundamentalCurve

variable {B E : Base} [B.Valid] [E.Valid] {r : Reversal B.R E.R}
  {T : Tower B} [T.Valid] {ξ : Back T E} [(turn T ξ).Valid]

attribute [local instance]
  TangentAPI.proved HaveCanSpec.proved EvalSimplex.proved HaveCompact.proved HaveSpectrum.proved EvalGapKit.proved

public theorem Bond.imprint (h : Bond r T ξ) : Imprint h := by
  exact h.imprint_of

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge
