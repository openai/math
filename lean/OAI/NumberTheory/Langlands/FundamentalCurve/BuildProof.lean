module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WallsAPI.BuildAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Assay
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.SecantBuild
public import OAI.NumberTheory.Langlands.Base.TransportAPI
public import OAI.NumberTheory.Langlands.Base.Returning
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI
public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSC.SC
public import OAI.NumberTheory.Langlands.FundamentalCurve.AtlasAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI
import OAI.NumberTheory.Langlands.OfCategoryIndependent

/-!
# Simultaneous escape
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped Ac

open ArithmeticIntersections

open Arith Cardinal

variable [LevelSourceAPI] [PersistenceAPI] [AtlasMapAPI] [KernelAPI]
  [Base.HaveHome] [DiagonalAPI] [PlaceBridgeAPI] [HaveTiltTrick]
  [TowerCompletionAPI] [HaveAtlas] [HaveSC]

private theorem escapes {B : Base} [B.Valid] (T : Tower B) [T.Valid] :
    T.D.action.Separates T.sepTime := by
  obtain ⟨r⟩ := B.nonempty_home UFrame.omega (mk_le_aleph0.trans aleph0_lt_continuum.le)
  obtain ⟨_, ⟨d⟩⟩ := DiagonalAPI.diag r.p
  obtain ⟨A, _, -⟩ := HaveAtlas.valid T
  exact (Tower.separationTest T.complete.dense T.complete.scales d (r.preserves d) A).separates

private theorem walls [RankQuotients.{0}] {B : Base} [B.Valid] (T : Tower B) [T.Valid] :
    T.product.Valid ∧ T.SecantLaws := by
  have : T.unary.Attained := T.complete.attained
  have e : T.D.action.Separates T.sepTime := escapes T
  have v := T.product_valid_of_separates e
  exact ⟨v, T.secantLaws_of_separates e⟩

theorem wallsAPI [RankQuotients.{0}] : WallsAPI where
  valid T := (walls T).1
  laws T := (walls T).2

end OAI.NumberTheory.Langlands.FundamentalCurve
