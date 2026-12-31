module

public import OAI.NumberTheory.Langlands.LevelRegular
import OAI.NumberTheory.Langlands.FundamentalCurve.CompletionProof
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelRegularAPI.RegularClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelCoverAPI.CoverClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelAttainmentAPI.LevelAttainmentClosure

namespace OAI.NumberTheory.Langlands.FundamentalCurve

public theorem TowerCompletionAPI.proved : TowerCompletionAPI := by
  exact @towerCompletion_of_levels TransitionAPI.proved LevelRegularAPI.proved LevelCoverAPI.proved
    LevelAttainmentAPI.proved

public theorem TowerRegularAPI.proved : TowerRegularAPI := by
  exact @towerRegular_of_levels TransitionAPI.proved LevelRegularAPI.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
