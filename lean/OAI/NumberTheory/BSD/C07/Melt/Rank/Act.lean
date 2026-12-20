module

public import OAI.NumberTheory.BSD.C07.Melt.Rank.XP
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Act
import OAI.NumberTheory.BSD.C07.Melt.Lift
import OAI.NumberTheory.BSD.C12.BLex.WidthChange

/-!
# Matching the recipe with the coupled system

An active leg acts as expected between coupled base and high evaluations.
In particular for a solo leg the coupled splitting provides a base
anchor (generic or reduced) given the display of the cut.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 2

open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C07.Rank
open ShaFiniteness Stage Obj HeckeWeil.AR OrderDual
open scoped HeckeWeil.AR.DualLen
open Trial

namespace Scene
open AC

variable [RFClosed] {S : ArithSys} {E : Geo} {κ : Type} [Finite κ]
variable {s : Scene S E κ} {L : Leg κ}

omit [RFClosed] [Finite κ] in
lemma horizUnit (L : Leg κ) (t : MarkVal) :
    horizOp S.coord E L.r.z () L.c₁ L.c₁' t = zMap S E L.r L.d t := by
  rw [horizOp_def]
  refine congrArg Bundle.Hom.tensor (funext ?_)
  rintro ⟨⟩
  rw [ite_eq_left rfl]

namespace Active

variable {η : Type} [Finite η] {f : SetUp κ η} {b : η} {c c' : η → ℚ}
  (h : s.Active L f b c c')

include h

private lemma vertOp (t : MarkVal) :
    (s.C f).vertOp ⟨_, h.y⟩ s.a (s.hot L) t = s.yMap L t := by
  have e : (s.C f).view.e ⟨_, h.y⟩ = _ := h.v
  rw [Coupled.vertOp, e, Marks.arrow, hot_self, h.va]
  rfl

variable [CoupledActAPI] [AG.EncodeAPI] [AG.stage.GradeAPI]

open Bundle.Hom in
lemma acts {t} (ht : L.SlipOK E t) :
    (s.C f).splitMap (s.hot L) c' ∘ᵦ (s.C f).F.act _ _ (t.y * t.z) =
      s.yMap L t.y ⊗ₕᵦ horizOp S.coord E L.r.z b c c' t.z ∘ᵦ (s.C f).splitMap s.a c := by
  have ey : (s.C f).view.e ⟨_, h.y⟩ = _ := h.v
  have ez : (s.C f).zaxis b = _ := h.z
  have step : AxisStep ((s.C f).view.e ⟨_, h.y⟩) s.a (s.hot L) := by
    rw [ey]; exact s.hot_step L
  have y := h.valid.acts.y h.base h.mid step (s := t.y) (by
    rw [ey, hot_self, h.va]
    exact ht.1)
  have z := h.valid.acts.z h.mid h.high h.step (s := t.z) (by
    rw [ez, h.hz, h.hz']
    exact ht.2.1)
  have hy : t.y ∈ marks E ((s.C f).wt (s.hot L) c - (s.C f).wt s.a c) :=
    h.wt_y ▸ ht.1
  have hz : t.z ∈ marks E ((s.C f).wt (s.hot L) c' - (s.C f).wt (s.hot L) c) :=
    h.wt_z ▸ ht.2.1
  rw [mul_comm, (s.C f).F.act_mul h.valid.good_wt h.valid.good_wt h.valid.good_wt hz hy,
    ← comp_assoc, z, comp_assoc, y, ← comp_assoc, Coupled.zOp, Coupled.yOp, tens_comp_tens,
    comp_id, id_comp, h.vertOp, Coupled.plainOp, ez]

end Active

abbrev coupled (s : Scene S E κ) (L : Leg κ) (a₀ : κ → ℚ) := s.C (L.set₁ a₀)

namespace Solo

variable {a₀ : κ → ℚ} (h : s.Solo L a₀)
include h

variable [AmbientAPI]

lemma good_diag {a c : ℚ} (ha : 0 < a) (hc : 0 < c) :
    (s.coupled L a₀).F.Good (L.r.diag a c) := by
  obtain ⟨_,fit,_,e⟩ := h.widths ha hc
  exact e ▸ h.valid.good fit

lemma good_half : (s.coupled L a₀).F.Good (L.r.halfB L.d) :=
  h.good_diag (half_pos L.d.aq_pos) (half_pos L.d.cq_pos)

lemma good_base : (s.coupled L a₀).F.Good L.diag :=
  h.good_diag L.d.aq_pos L.d.cq_pos

lemma good_high : (s.coupled L a₀).F.Good (L.r.highB L.d) :=
  h.good_diag L.d.hotAQ_pos L.d.hotCQ_pos

variable [CoupledActAPI] [AG.EncodeAPI] [AG.stage.GradeAPI]

private lemma acts₁ {t} (ht : L.SlipOK E t) :
    (h.valid.split h.high).hom ∘ᵦ (s.coupled L a₀).F.act _ _ (t.y * t.z) =
      s.baseMap L t ∘ᵦ (h.valid.split h.base).hom := by
  have e := h.acts ht
  rw [horizUnit] at e
  exact e

theorem anchored {D : s.GenericCut L} {X : (s.coupled L a₀).F.gen.Cut}
    (hs : ((s.coupled L a₀).splitMap s.a L.c₁).fiber.map
      (X.eval ((s.coupled L a₀).wt s.a L.c₁)) = ofDual D) :
    s.Anchored L D X := by
  rw [Anchored, ← h.width, ← h.width']
  exact ⟨(h.valid.split h.base).fiber, (h.valid.split h.high).fiber, hs,
    fun _ ht => ⟨congrArg Bundle.Hom.fiber (h.acts₁ ht)⟩⟩

theorem anchoredAt [LexRedAPI] {P : S.A.Point}
    {D : s.BoardCut L P} {X : ((s.coupled L a₀).F.red P).Cut}
    (hs : (h.valid.splitAt P h.base).hom.map
      (X.eval ((s.coupled L a₀).wt s.a L.c₁)) = ofDual D) :
    s.Anchored L D X := by
  rw [Anchored, ← h.width, ← h.width']
  exact ⟨h.valid.splitAt P h.base, h.valid.splitAt P h.high, hs,
    fun _ ht => ⟨(s.coupled L a₀).F.compareTo_act P _ _ _ _ (h.acts₁ ht)⟩⟩

end Solo

/-! ### Board threshold -/

variable (s L) (P : S.A.Point)

abbrev mask (W : (P.obj s.Y).DCut) (g : Option ℝ) : s.BoardCut L P :=
  P.dbox _ _ W ⊤ ⊓
    g.elim ⊤ ((s.board L).diagAt P (.axis L.i) () L.τ L.d.ell)

abbrev hit (g : Option ℝ) :=
  (s.R L).hitAt s.T L.i L.τ s.a s.B s.w P g

theorem observe_mask (W : (P.obj s.Y).DCut) (g : Option ℝ) (k : Sig) :
    s.observe L P (s.mask L P W g) k = P.dbox _ _ W ⊤ ⊓ s.hit L P g k := by
  rw [observe, mask, hit]
  cases g with
  | none =>
    rw [Option.elim_none, inf_top_eq, Recipe.sprayAt_dbox_top, Recipe.hitAt_none, inf_comm]
  | some e =>
    rw [Option.elim_some, ((s.R L).spray_embed ..).inf, Recipe.sprayAt_dbox_top,
      Recipe.hitAt_some]
    exact inf_left_comm ..

end Scene
end OAI.NumberTheory.BSD.C07.Rank
