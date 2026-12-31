module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Camp
import OAI.NumberTheory.Langlands.FundamentalCurve.VatSupply
import OAI.NumberTheory.Langlands.FundamentalCurve.IntervalAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TotalProof

/-! Closure for CampBudget. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

public theorem CampBudget.proved : CampBudget := by
  exact @campBudget IntervalAPI.proved TotalKit.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
