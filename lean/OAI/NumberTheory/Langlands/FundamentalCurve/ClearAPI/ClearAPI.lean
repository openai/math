module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PointClearAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.ClearSpec.ClearJoint
import OAI.NumberTheory.Langlands.FundamentalCurve.IntervalAPI

/-! Closure module for `ClearAPI`. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

public theorem ClearAPI.proved : ClearAPI := by
  have := IntervalAPI.proved
  exact ClearSpec.api

end OAI.NumberTheory.Langlands.FundamentalCurve
