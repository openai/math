module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.ToricReturn.ComponentToricReturn
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.ReturnTheorem
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.ClosureFrameReturn
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.FrameSource.ClosureFrameSource
import OAI.NumberTheory.Langlands.Base.HaveDual
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit

/-! Toric return theorem closure. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp

open ArithmeticIntersections

public theorem ToricReturn.proved : ToricReturn := by
  let := FrameSource.proved
  let := FrameReturn.proved
  let := Base.haveDual
  let := Arith.haveGroupingKit
  exact @toricReturn _ _ _ _ @WithPassive.proved

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
