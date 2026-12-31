module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ActiveTapeAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Insertion
import OAI.NumberTheory.Langlands.FundamentalCurve.InsertionProof
import OAI.NumberTheory.Langlands.FundamentalCurve.ActiveProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Backdrop.ProductClosureBackdrop
import OAI.NumberTheory.Langlands.FundamentalCurve.ProductClosureSecants
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSourceAPI.Source
import OAI.NumberTheory.Langlands.FundamentalCurve.CompletionClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.PersistenceClosure
import OAI.NumberTheory.Langlands.Base.HaveRelay
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI.DiagonalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridgeAPI.PlaceBridgeClosure
import OAI.NumberTheory.Langlands.RankQuotClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChargeTensorClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSCClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI.Optimizers
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tests
import OAI.CategoryTheory.Langlands.WitnessClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LieClosure
import OAI.NumberTheory.Langlands.Transverse.BaseStrongAPI.StrongClosure
import OAI.NumberTheory.Langlands.Transverse.BaseTailsAPI.BaseClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelCoverAPI.CoverClosure
import OAI.NumberTheory.Langlands.Base.HaveHome

/-!
# Closure: ActiveTapeAPI, ActiveAPI, ProductLawsAPI, InsertionAPI
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open CategoryTheory.Langlands ArithmeticIntersections

theorem InsertionAPI.proved : InsertionAPI := by
  exact @insertionAPI WallsAPI.proved LevelSourceAPI.proved TowerCompletionAPI.proved
    PersistenceAPI.proved Base.haveRelay Arith.DiagonalAPI.proved Arith.PlaceBridgeAPI.proved
    inferInstance Arith.HaveTiltTrick.proved Arith.ChargeTensorAPI.proved haveSC

theorem ActiveTapeAPI.proved : ActiveTapeAPI := by
  exact @activeTapeAPI Tower.Backdrop.proved TowerCompletionAPI.proved OptimizationAPI.proved
    FiniteTestAPI.proved witnessAPI LieQuotientSeparationAPI.proved Transverse.BaseStrongAPI.proved
    Transverse.BaseTailsAPI.proved LevelCoverAPI.proved inferInstance InsertionAPI.proved Base.haveHome
    Arith.DiagonalAPI.proved Arith.PlaceBridgeAPI.proved

theorem ActiveAPI.proved : ActiveAPI := by
  exact ActiveTapeAPI.proved.toActiveAPI

theorem ProductLawsAPI.proved : ProductLawsAPI := by
  exact ActiveAPI.proved.toProductLawsAPI

end OAI.NumberTheory.Langlands.FundamentalCurve
