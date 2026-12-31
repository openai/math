module
public import OAI.ArithmeticGeometry.Langlands.LAND.Room.Shift
public import OAI.NumberTheory.Langlands.WireRealization
public import OAI.NumberTheory.Langlands.WireSys.Spectate

import OAI.NumberTheory.Langlands.WireSys.OfCategoryComplete
import OAI.NumberTheory.Langlands.OfCategoryIndependent
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.WireSys.IndependentSpectator
import OAI.NumberTheory.Langlands.ModelProperties

/-! Shift for an actual extension-category spectator. -/

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.LAND

open NumberTheory.Langlands

open ArithmeticIntersections.Battery

/-- Rank-only common-factor elimination for clear labels. -/
@[expose] public def Eliminate : Prop :=
  ∀ {C D : Ac.{0}} [Tensor C] [Abel C] [Measured C]
    [Tensor D] [Abel D] [Measured D] [TensorMeasured D] [LengthComplete D]
    {F : TFun C D}, F.Scales 1 →
  ∀ {H : D} {h} (R : Room (((WireSys.ofCategory D).spectate H h).pull F)),
    ∃ (B : Ac.{0}) (_ : Tensor B) (_ : Abel B) (_ : Measured B) (_ : TensorMeasured B)
      (_ : LengthComplete B) (g : TFun C B), g.Scales 1 ∧ Nonempty (R.Shift g.wireSys)

variable {C : Ac.{0}} [Tensor C] [Abel C] [Measured C]


@[expose] public def WireCompletion : Prop :=
  ∀ {C : Ac.{0}} [Tensor C] (S : WireSys C), S.Independent →
    ∃ T : WireSys C, T.Independent ∧ T.Complete ∧ Nonempty (S.Emb T)

private def marks (C : Ac.{0}) [Abel C] [Measured C] : Set (Mark C) :=
  {m | m.r = (len C).rk m.f}

omit [Abel C] [Measured C] in
private theorem rank_map {D : Ac.{0}} [Tensor D] [Abel D] [Measured D] [TensorMeasured D]
    (F : TFun C D) {X Y} (f : Mor X Y) :
    rk (F.wireSys.map f ⊤) = (len D).rk (F.map f) := by
  change (len D).sb ((F.map f).push ⊤) = _
  rw [Mor.push_top]; rfl

private theorem trial {D : Ac.{0}} [Tensor D] [Abel D] [Measured D] [TensorMeasured D]
    {F : TFun C D} (ex : F.Scales 1) {H : D} {h} :
    ((WireSys.ofCategory D).spectate H h).pull F ∈ trials (len C) (marks C) := by
  let W := WireSys.ofCategory D
  let S := (W.spectate H h).pull F
  let e : F.wireSys.Emb S := (W.spectateEmb H h).pull F
  have cent {Y} (q : F.wireSys.pred Y) : Central S (e q) := by
    intro X p
    apply S.discrepancy_eq_zero_iff.mp
    exact ((W.spectate H h).pull_discrepancy F p (e q)).trans
      (W.discrepancy_spectateEmb_eq_zero H h p q)
  change S ∈ _
  constructor
  · intro X
    rw [← e.mass_eq]
    exact (WireSys.mass_ofCategory D (F X)).trans (ex.len_eq X)
  intro m hm
  constructor
  · rw [← e.app_top, ← e.app_map, e.rk_app, rank_map, ex.rk_eq]
    exact Eq.symm hm
  · rw [← e.app_top, ← e.app_map]; exact cent _
  · rw [← e.app_bot, ← e.app_pre]; exact cent _

public theorem eliminate_of (up : UpgradeSeeds) (co : WireCompletion)
    [HasWireRealizations.{0}] : Eliminate := by
  intro C D _ _ _ _ _ _ _ _ F ex H h R
  obtain ⟨T,t,i,⟨σ⟩⟩ := Room.shift up (trial ex) R
  obtain ⟨U,j,c,⟨f⟩⟩ := co T i
  obtain ⟨m⟩ := (inferInstance : Nonempty U.Model)
  let e := m.cut.comp f
  refine ⟨m.cat, _, _, _, _, inferInstance, m.wire, ?_, ⟨σ.post e⟩⟩
  rw [AF.scales_one_iff_rk]
  intro X Y g
  rw [← rank_map, ← e.app_top, ← e.app_map, e.rk_app]
  exact (t.2 ⟨X,Y,g,(len C).rk g⟩ rfl).ran

end OAI.ArithmeticGeometry.Langlands.LAND
