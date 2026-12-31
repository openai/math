module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Floating
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermWindow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermMask
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermLoss
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Excess
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpCylClosure

/-!
Proof closure target: GermAPI.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

attribute [local instance] Arith.EvalRank.proved GermCylinderAPI.proved
attribute [local instance] GermSpecAPI.of_cylinder

public theorem GermExactAPI.proved : GermExactAPI := by
  exact GermExactAPI.of_spec

public theorem GermAPI.proved : GermAPI := by
  let := Arith.SpCylAPI.proved
  exact { GermMaskAPI.of_spec, GermExactAPI.proved with }

public theorem FloatingAPI.proved : FloatingAPI := by
  constructor
  intro R P γ hg b A ha X Y hx hy
  unfold Arith.Bundle.Floats at hx hy
  exact (hg.exchange_base b A A _ ha ha
    (by simpa only [zero_sub] using hx) (by simpa only [zero_sub] using hy)).bar_inf hg

end OAI.NumberTheory.Langlands.ArithmeticIntersections
