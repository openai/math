module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Glint.Intrinsic
import OAI.NumberTheory.Langlands.FundamentalCurve.Glint.IntrinsicProof
import OAI.NumberTheory.Langlands.RankQuotClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChamberClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure

/-! Closure. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Glint

open ArithmeticIntersections

public theorem IntrinsicTrials.proved : IntrinsicTrials := by
  exact @IntrinsicTrials.proof rankQuotients Arith.ChamberGrade.proved Arith.EvalRank.proved

end OAI.NumberTheory.Langlands.FundamentalCurve.Glint
