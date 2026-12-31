module

public import OAI.NumberTheory.Langlands.FundamentalCurve.IntervalCover
import OAI.NumberTheory.Langlands.FundamentalCurve.CoverCriterionProof
import OAI.NumberTheory.Langlands.Transverse.BaseTailsAPI.BaseClosure
import OAI.NumberTheory.Langlands.Transverse.BaseStrongAPI.StrongClosure
import OAI.CategoryTheory.Langlands.WitnessClosure

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open CategoryTheory.Langlands

public theorem CoverCriterionAPI.proved : CoverCriterionAPI := by
  exact @coverCriterion witnessAPI Transverse.BaseStrongAPI.proved Transverse.BaseTailsAPI.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
