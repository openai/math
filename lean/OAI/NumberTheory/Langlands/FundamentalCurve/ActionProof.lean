module

public import OAI.NumberTheory.Langlands.LevelActionAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SourceAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI
import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Witness

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

public theorem singleLevelAction_of_apis [HaveTiltTrick] [HaveTapeSource]
    [OptimizationAPI] : SingleLevelActionAPI where
  laws := by
    intro B _ _ G _ _ _ _ _ m h
    obtain ⟨_,_,_,hp⟩ := h.exists_witness
    exact hp.source_good.optimizerLaws

end OAI.NumberTheory.Langlands.FundamentalCurve
