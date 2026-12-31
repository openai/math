module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Returns
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.ClosureGauge
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.FrameCompare
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.FrameBack
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.ExtractFull
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.PassiveClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure

/-! Toric return theorem closure. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp

open ArithmeticIntersections

attribute [local instance]
  FrameCompare.proved FrameBack.proved Toric.axesFull twistAPI Arith.HaveCanSpec.proved

public theorem FrameReturn.proved : FrameReturn := by
  exact Comp.returns

public theorem WithPassive.proved : WithPassive := by
  have := Toric.passiveClosure (by
    intro B _ w H G _ S h k c L K
    exact HB.Law.unique h k c)
  exact @withPassive _ _ _ this

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
