module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ActiveRegular
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Build.BuildLaws
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.KernelLabels
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.RealizableProof

/-!
# Active realization APIs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open CategoryTheory.Langlands

open scoped Ac

open ArithmeticIntersections


open Arith Tower Transverse
open scoped Tower.Build

variable [Backdrop] [TowerCompletionAPI] [OptimizationAPI] [FiniteTestAPI]

private theorem results {B : Base} [B.Valid] {T : Tower B} [T.Valid]
    {J : Type} [Finite J] {y : J} (e : T.Active y) [e.Valid] : e.Laws where
  tower_valid := Build.valid e
  regular := by
    obtain ⟨A,ha,-⟩ := HaveAtlas.valid T
    exact e.self.regular A
  d_cut p := Build.d_cut e p
  clear_iff p := Build.clear e p
  stage L p := Build.stage e L p

variable [WitnessAPI] [LieQuotientSeparationAPI] [BaseStrongAPI] [BaseTailsAPI]
  [LevelCoverAPI] [RankQuotients.{0}] [InsertionAPI] [Base.HaveHome] [DiagonalAPI] [PlaceBridgeAPI]

attribute [local instance] Tower.realizable

theorem activeTapeAPI : ActiveTapeAPI where
  laws _ := Build.productLaws kernelLabels
  active T := Realizable.active (T := T)
  clear T := Realizable.clear (T := T)
  results := results
  activeTape := Build.tape

end OAI.NumberTheory.Langlands.FundamentalCurve
