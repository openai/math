module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.PointCriterion

import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Glide
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.PointFrame
import OAI.NumberTheory.Langlands.Base.HaveDual
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.ClosureGauge
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.FrameSource.ClosureFrameSource
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.ClosureFrameReturn
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.ExtractFull

/-! Component level point criterion closure. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

public theorem Comp.LevelPoint.proved : Comp.LevelPoint := by
  let := Base.haveDual
  let := Arith.haveGroupingKit
  let := Comp.twistAPI
  let := Comp.FrameSource.proved
  let := Comp.FrameReturn.proved
  let := Toric.extractFull
  let := Comp.pointFrame
  exact @Comp.levelPoint _ _ _ _

end OAI.NumberTheory.Langlands.FundamentalCurve
