module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AtlasAmplify
public import OAI.NumberTheory.Langlands.FundamentalCurve.Simultaneous
import OAI.NumberTheory.Langlands.FundamentalCurve.AtlasProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.RealizeAPI.Closure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSCClosure
import OAI.CategoryTheory.Langlands.WitnessClosure
import OAI.NumberTheory.Langlands.Transverse.BaseStrongAPI.StrongClosure
import OAI.NumberTheory.Langlands.Transverse.BaseTailsAPI.BaseClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LieClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelCoverAPI.CoverClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.CompletionClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SetupAPI.Setup
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.MotionAPI.Motion
import OAI.NumberTheory.Langlands.ArithmeticIntersections.CoreAPI.ClosureCore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.AtlasUnitProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Finish.Artin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.TapeClosure

/-!
# Closure: HaveSimultaneous, AtlasAmplifyAPI, HaveAtlas
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open CategoryTheory.Langlands ArithmeticIntersections

theorem HaveSimultaneous.proved : HaveSimultaneous := by
  exact @haveSimultaneous Qualify.RealizeAPI.proved haveSC witnessAPI
    Transverse.BaseStrongAPI.proved Transverse.BaseTailsAPI.proved
    LieQuotientSeparationAPI.proved LevelCoverAPI.proved TowerCompletionAPI.proved
    Jet.SetupAPI.proved Jet.MotionAPI.proved CoreAPI.proved Arith.HaveTiltTrick.proved

theorem AtlasAmplifyAPI.proved : AtlasAmplifyAPI := by
  exact @atlasAmplifyAPI HaveSimultaneous.proved Mixed.Finish.haveArtinLabel
    Arith.HaveTiltTrick.proved TapeMap.tapeAPI Transverse.BaseStrongAPI.proved

theorem HaveAtlas.proved : HaveAtlas := by
  exact AtlasAmplifyAPI.proved.toHaveAtlas

end OAI.NumberTheory.Langlands.FundamentalCurve
