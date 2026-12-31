module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelCoverAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.RealizeProof
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelClosureArtin
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.RealizeAPI.Closure

namespace OAI.NumberTheory.Langlands.FundamentalCurve

public theorem CoverRealizationAPI.proved : CoverRealizationAPI := by
  exact @coverRealization_of_apis scalarLevelAPI Qualify.RealizeAPI.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
