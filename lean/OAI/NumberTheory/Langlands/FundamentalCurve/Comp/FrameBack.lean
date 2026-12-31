module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Returns
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.FrameCompare
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Stamp
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.ClosureGauge
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.SeedFull
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.ExtractFull
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure

/-! Toric return (i) closure. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp

open ArithmeticIntersections

public theorem FrameBack.proved : FrameBack := by
  let := Arith.HaveCanSpec.proved
  let := Arith.haveGroupingKit
  let := twistAPI
  let := stampAPI
  let := Toric.axesFull
  let := Toric.seedFull
  exact frameBack

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
