module

public import OAI.NumberTheory.BSD.C13.Casting.Panel
public import OAI.NumberTheory.BSD.C12.Test.DegreeAPI
public import OAI.NumberTheory.BSD.C07.Horiz.Linear
public import OAI.NumberTheory.BSD.C06.XP.Existence
public import OAI.NumberTheory.BSD.C06.XP.Stage
public import OAI.NumberTheory.BSD.C06.Lex.Cogen
public import OAI.NumberTheory.BSD.AG.Marks.API

import OAI.NumberTheory.BSD.C13.Frame.Good
import OAI.NumberTheory.BSD.C12.BLex.XPExistence
import OAI.NumberTheory.BSD.C06.XP.BinaryOps
import OAI.NumberTheory.BSD.C12.BLex.Reassociate

/-!
# Building the panel

* Form both total and staging products.
* Transfer of ambient anchor calibration: use quaternionic tests from the
  input at references; volume entry there zero, so remains zero under XP,
  and degree entry scales simply by the external rank polynomial.
* To use stage energy, reassociate by XP
  (a different splitting of the **same** module); coherent association
  ensures that masks correspond.
-/

set_option autoImplicit false
noncomputable section

-- See BSD.AG.Marks.Hom.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

namespace OAI.NumberTheory.BSD.C13.Casting
open AG BSD.Mixed
open RankCircuits.EC (Geo)

section Testing

variable {E : Geo} {A : AC} [A.Tensor] [A.Ntensor] {k : A.KLin Kalg}
  {s t u : Scope}
  {P : Probes E A.N}
  {F : BLex (widthChart E s) A}
  {G : BLex (widthChart E t) A}
  {M : BLex (widthChart E u) A}

omit [A.Ntensor] in
private theorem regular_gen (h : F.Regular k) : F.gen.Regular k.G :=
  ⟨h.linear.gen, h.hasGood.gen⟩

variable [Probes.DegreeAPI] [Probes.API]

/-- When the volume test vanishes, exterior tensoring propagates
the vanishing and scales the degree test. -/
private theorem scale_when_null (hp : P.Good k.N) (x : BLex.IsBox₂ F G M)
    (part : FParts₂ s t u) (hf : F.Regular k) (hg : G.Regular k)
    {U V W : Width} (hu : GoodWidthIn s U) (hv : GoodWidthIn t V) (hw : W = U + V)
    {i j} (hi : i ∈ t) (hj : j ∈ t)
    (hz : (P.gen.H G.gen V).entry i j = 0) :
    (P.gen.H M.gen W).entry i j = 0 ∧
      (P.dH M W).entry i j = F.rankEuler U • (P.dH G V).entry i j := by
  constructor
  · rw [hw, hp.degree.good_gen.api.H_box_right x.gen part
      (regular_gen hf) (regular_gen hg) hu.2 hv.2 hi hj, hz, smul_zero]
  · rw [hw, hp.degree.dH_box_right x part hf hg hu.2 hv.2 hi hj, hz, smul_zero, add_zero]

end Testing

variable {X : Case} {S : ArithSys} {d : ℕ}
  (F : Bank X S) (L : Layout X d)
  (V : BLex (widthChart X.E (vScope X d)) S.A)

section Lighting

variable [stage.GradeAPI] [stage.SetupAPI] [EncodeAPI] [MarkAPI]
  [LexMod.XPUpgradeAPI] [Horiz.PlainAPI] [LightXP]

/- Reassociate to import light from the stage `H`. -/
private theorem spread
    {T : BLex (widthChart X.E L.total) S.A}
    {H : BLex (widthChart X.E L.stage) S.A}
    (box : BLex.IsBox₂ V (F.side L) T)
    (other : BLex.IsBox₂ V (F.aux L.refs) H)
    (side : BLex.IsBox₂ (Horiz.plain S.coord X.E L.zScope) (F.aux L.refs) (F.side L))
    (f : Light L.stageSplit H) {t : Tiles} (I : Inlay t f) :
    ∃ (g : Light L.totalSplit T) (J : Inlay t g),
      g.lamp = f.lamp ∧ g.colors = f.colors ∧
        ∀ n i m, other.gen.IsMap other.gen m (LexMod.id _) (I.mask n i) →
          box.gen.IsMap box.gen m (LexMod.id _) (J.mask n i) := by
  let Q := Horiz.plain S.coord X.E L.zScope
  let y : BLex.IsBox₂ (F.aux L.refs) Q (F.side L) :=
    BLex.XP₂.ofOver _ _ _ side.over.swap
  have parts : LexMod.BoxAssoc (vScope X d) L.refs L.zScope L.stage L.side L.total :=
    ⟨L.parts_stage, L.parts_side.swap, L.parts_total, L.parts_total_side⟩
  obtain ⟨l, coh⟩ : ∃ l : BLex.IsBox₂ H Q T, parts.Coherent other.gen y.gen l.gen box.gen :=
    ⟨_, (parts.assocLeftB_coherent other y box).gen⟩
  have neu (a) (_ : ∀ i ∈ L.zScope, 0 < a i) :
      (Q.eval ((Split.allM L.zScope L.z_uniform).diag a)).Neutral :=
    (Horiz.plainLaws S.coord X.E).neutral
      ⟨⟨_, L.z_uniform⟩, (Split.allM _ L.z_uniform).good_diag _⟩
  obtain ⟨g, lamp, colors, p⟩ := f.markerExtension l L.extends_total neu
  obtain ⟨J, hj⟩ := p I
  exact ⟨g, J, lamp, colors, fun n i _ hx =>
    (coh.isMap_iff coh hx y.gen.isMap_id).mp (hj n i)⟩

end Lighting

section TestingPanel

variable [Probes.DegreeAPI] [Probes.API]

private theorem panel_scale
    {T : BLex (widthChart X.E L.total) S.A}
    (box : BLex.IsBox₂ V (F.side L) T)
    (side : BLex.IsBox₂ (Horiz.plain S.coord X.E L.zScope) (F.aux L.refs) (F.side L))
    (hv : V.Regular S.k)
    (hs : (F.side L).Regular S.k)
    (hq : (Horiz.plain S.coord X.E L.zScope).Regular S.k)
    (hr : (F.aux L.refs).Regular S.k)
    (he : (F.aux L.refs).Exact)
    (P : Probes X.E S.A.N) (hp : P.Good S.k.N) (a c : Fin d → ℚ) :
    ∃ r : ℝ, ∀ i ∈ L.refs, ∀ j ∈ L.refs,
      (P.dH T (L.pairs.center a c 0)).entry i j =
        r • (P.dH (F.aux L.refs) 0).entry i j := by
  refine ⟨V.rankEuler (vWidth X a 0) *
    (Horiz.plain S.coord X.E L.zScope).rankEuler (L.hWidth c 0), ?_⟩
  intro i hi j hj
  have hz : (P.gen.H (F.aux L.refs).gen 0).entry i j = 0 := by
    rw [hp.degree.good_gen.api.H_exact_zero hr.linear.gen he.gen .zero]
    simp [QPair.entry]
  have sideTest := scale_when_null hp side L.parts_side hq hr
    (L.hWidth_marker c) .zero (add_zero _).symm hi hj hz
  have totalTest := scale_when_null hp box L.parts_total_side hv hs
    (vWidth_good X a 0) (L.side_width_good c 0) (L.center_eq ..)
    (L.parts_side.right hi) (L.parts_side.right hj) sideTest.1
  rw [totalTest.2, sideTest.2, mul_smul]

end TestingPanel

variable [PureAPI] [Horiz.PlainAPI] [Horiz.PlainLinear]
    [Probes.DegreeAPI] [Probes.API] [LightXP]
    [LexCogenAPI] [LexMod.XPAPI] [LexMod.XPStageAPI] [LexMod.XPUpgradeAPI]
    [stage.GradeAPI] [stage.SetupAPI] [EncodeAPI] [MarkAPI]

public theorem panelAPI : PanelAPI := by
  constructor
  intro X S d F L V lin good
  have hl := F.linear L.sideFrame
  have hr := F.aux_linear L.refs_uniform
  have hq := Horiz.plain_isLinear S X.E ⟨_, L.z_uniform⟩
  let Q := Horiz.plain S.coord X.E L.zScope
  obtain ⟨side⟩ : Nonempty (BLex.IsBox₂ Q (F.aux L.refs) (F.side L)) := by
    rw [Bank.side, Bank.moduleOn_def]
    exact ⟨(L.parts_side.canBBox _ hq hr).isBox⟩
  obtain ⟨H, ⟨other⟩⟩ : ∃ H : BLex (widthChart X.E L.stage) S.A,
      Nonempty (BLex.IsBox₂ V (F.aux L.refs) H) :=
    ⟨_, ⟨(L.parts_stage.canBBox _ lin hr).isBox⟩⟩
  obtain ⟨T, ⟨box⟩⟩ : ∃ T : BLex (widthChart X.E L.total) S.A,
      Nonempty (BLex.IsBox₂ V (F.side L) T) :=
    ⟨_, ⟨(L.parts_total_side.canBBox _ lin hl).isBox⟩⟩
  have p : ∀ _ : Fin d, 0 < (1 : ℚ) := fun _ => zero_lt_one
  have gs W (hw : L.sideSplit.pos W) : (F.side L).Good W :=
    F.good (s := ⟨L.zScope, L.refs, W⟩) (L.sideFrame.split_pos.mp hw)
  have gq : Q.Good (L.hWidth (fun _ => 1) 0) :=
    (Horiz.plainLaws S.coord X.E).good
      ⟨⟨⟨_, L.z_uniform⟩, L.hWidth_marker _⟩, L.hWidth_pd p⟩
  have e := F.aux_exact L.refs_uniform
  exact ⟨{
    T := T
    box := box
    linear := box.isLinear_left (L.parts_total_side.boxOK X.E) lin
    good := box.good_pos L.split_total_side good gs _
    scale := panel_scale F L V box side ⟨lin, (good _ (vWidth_pos X p 0)).hasGood⟩
      ⟨hl, (gs _ (L.side_width_pos p 0)).hasGood⟩ ⟨hq, gq.hasGood⟩ ⟨hr, e.hasGood⟩ e
    H := H
    other := other
    spread := spread F L V box other side
  }⟩

end OAI.NumberTheory.BSD.C13.Casting
