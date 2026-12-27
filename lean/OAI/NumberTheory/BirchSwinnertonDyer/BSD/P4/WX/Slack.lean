module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Zigzag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Spectator
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FrameG
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Broad.Broad

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
open scoped ENNReal
namespace BSD.P4
open P2 Log SharedCat


/-!
# Pay arbitrarily little on a specified axis

A variant of `WX.Quiet` with one extra axis which is not quiet.
With a strictly positive width slack on this axis (in the lower or upper
direction) we can count it even if nontrivial seams are incident to it.
This is used in interpolation and the full-box bound.
-/

namespace WX.Loose

open Filter LegTwist

variable {C : Context} {W : WX C} {g : Glass C.R} {b : Bool}
    (hl : W.Loose g b) {w : W.α → Wrd W.I} (hw : W.Valid w)
    {ps : List (Cut W.T)} {vs : List W.I} (f : W.Rooted b ps vs)
    (d : W.T) {i : W.I} (ha : Away ps i)

private lemma cheap (W : WX C) (ε : ℝ) (he : 0 < ε) :
    Twist.Nimble.Cheap W.I W.S (Ctrl W.b.u ℝ) (Ctrl.const _ ε) := by
  let h := Bound.Lin.const W.b.u (Real.log ε)
  have e : Ctrl.const W.b.u ε = h.mult 1 := by ext; simp [Real.exp_log he]
  exact e ▸ Broad.cheap h

def Slack {α : Type} {u : α → ℝ} (x y : Ctrl u ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ x + Ctrl.const _ ε ≤ y

include hl f ha
open SeamTuple in
private lemma move {U : Set W.I} (hU : ∀ j ∈ U, j ≠ i → j ∈ vs)
    (σ : Ctrl W.b.u ℝ → Ctrl W.b.u ℝ)
    (slack : Slack (W.margins hw d.leg i) (σ (d.twist.width i))) :
    ∃ δ, Move rectangle (RΓ (W.XG g w)) ps δ ∧
      Corners ps d (fun x =>
        x.twist.seam.Fits U (σ ∘ x.twist.width + δ - W.margins hw x.leg)) := by
  let price (x : W.T) := W.margins hw x.leg - σ ∘ x.twist.width
  have : IsDirectedOrder (W.I → Ctrl W.b.u ℝ) := ⟨fun a b => by
    choose t ta tb using fun j => exists_ge_ge (a j) (b j)
    exact ⟨t,ta,tb⟩⟩
  obtain ⟨ε,he,slack⟩ := slack
  obtain ⟨t, ht⟩ : ∃ t, Corners ps d (fun x =>
      ∃ c, x.twist.seam.Bill Set.univ c ∧ price x + due Set.univ c ≤ t ∧
        due Set.univ c i ≤ Ctrl.const _ ε) := by
    apply Eventually.exists (f := atTop)
    apply Corners.eventually
    intro qs _
    set x := d - _
    obtain ⟨c,hc,hi⟩ := cheap W ε he x.twist.seam i
    exact (eventually_ge_atTop (price x + due Set.univ c)).mono fun _ ht => ⟨c,hc,ht,hi⟩
  obtain ⟨δ,m,hv,hpos⟩ := (hl.flex hw).gain_away f t
  refine ⟨δ,m,fun qs hq => ?_⟩
  set x := d - _
  obtain ⟨c,hc,hd,hi⟩ := ht qs hq
  have hfit : x.twist.seam.Fits .univ (due .univ c) :=
    fits_def.mpr ⟨c,hc,fun _ _ => le_rfl⟩
  refine ((hfit.subset (Set.subset_univ U))).mono ?_
  intro j hj
  obtain rfl | hn := eq_or_ne i j
  · obtain ⟨-,-,hlg,hwid⟩ := ha.corners d qs hq
    have hm : W.margins hw x.leg i = W.margins hw d.leg i := by
      ext; simp only [margins, Leg.sliceMargin_apply, x, hlg]
    apply le_sub_iff_add_le'.mpr
    rw [Pi.add_apply, Function.comp_apply, hm, hwid]
    exact ((add_le_add le_rfl hi).trans slack).trans (le_add_of_nonneg_right (hpos i ha))
  · have bnd := (hd j).trans (hv j (hU j hj hn.symm))
    change W.margins hw x.leg j - σ _ + due _ _ _ ≤ _ at bnd
    exact le_sub_iff_add_le'.mpr (sub_le_iff_le_add'.mp ((add_sub_right_comm ..).le.trans bnd))

lemma lower_slack (hne : i ∉ vs)
    (hs : Slack (W.margins hw d.leg i) (-d.twist.width i)) :
    ((RΓ (QSlot (W.XG g w) ps)).obj d).IsGE 1 := by
  classical
  apply (((hl.regular hw f.forest).slot_rel.app d).isGE _).mp
  let U : Set W.I := (i :: vs).toFinset
  have deg : (U.ncard : ℤ) - ps.length = 1 := by
    rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup (.cons hne f.nodup),List.length_cons,f.length]
    simp
  rw [← deg]
  obtain ⟨δ,m,h⟩ := hl.move hw f d ha (U := U) (by simp [U]; grind) Neg.neg hs
  exact (hl.flex hw).lower_move m (h.mono fun _ t => by
    rw [sub_eq_add_neg δ, add_comm δ]
    exact t)

lemma upper_slack (hfull : ∀ j, j ≠ i → j ∈ vs)
    (hs : Slack (W.margins hw d.leg i) (d.twist.width i)) :
    Concentrated (QSlot (W.XG g w) ps) d := by
  apply (hl.regular hw f.forest).concentrated_iff.mpr
  obtain ⟨δ,m,h⟩ := hl.move hw f d ha (U := Set.univ) (fun j _ => hfull j) id hs
  simpa using (hl.flex hw).upper_move m h


end WX.Loose

namespace WX

open Loose LegTwist
variable {C : Context} (W : WX C)

/-- Scalar ambient system. -/
abbrev sheet := W.XG (.clear _) 1

lemma seed_valid : W.Valid 1 := .one _ W.allows

lemma margin_scalar (i : W.I) (l : W.I → W.L) (hl : l i = 0) :
    W.margins W.seed_valid l i = 0 := by
  ext
  simp [margins, hl]

/-- Twist with one pole offset. -/
abbrev nominal (i : W.I) (p : Pole) : W.T :=
  base W.ref + unary i (Ctrl.const _ p)

@[simp] lemma nominal_leg (i p) : (W.nominal i p).leg = 0 := by simp [nominal]

lemma nominal_width (i p) (k) : (W.nominal i p).twist.width i k = C.R.b + p.width := by
  simp only [nominal, twist_add, twist_base, twist_unary, Twist.width_add, Pi.add_apply,
    Twist.width_base, Twist.width_unary_eq]
  change C.R.ref.width + p.width = _
  rw [C.R.width_ref]

variable {W} (hl : W.Loose (.clear _)) {ps : List (Cut W.T)} {vs : List W.I}
    (f : W.Rooted true ps vs) (d : W.T) {i : W.I} (ha : Away ps i)
    (hleg : d.leg i = 0) {w : ℝ} (hw : ∀ k, d.twist.width i k = w)
include hl f ha hleg hw

lemma Loose.lower_scalar (hne : i ∉ vs) (hn : w < 0) :
    ((RΓ (QSlot W.sheet ps)).obj d).IsGE 1 := by
  apply hl.lower_slack W.seed_valid f d ha hne
  rw [margin_scalar W _ _ hleg]
  exact ⟨-w, neg_pos.mpr hn, by rw [zero_add]; intro k; simp [hw]⟩

lemma Loose.upper_scalar (hfull : ∀ j, j ≠ i → j ∈ vs) (hp : 0 < w) :
    Concentrated (QSlot W.sheet ps) d := by
  apply hl.upper_slack W.seed_valid f d ha hfull
  rw [margin_scalar W _ _ hleg]
  exact ⟨w, hp, by rw [zero_add]; intro k; exact (hw k).ge⟩

omit f ha hleg hw
lemma Loose.nominal_concentrated [Subsingleton W.I] (i : W.I) (p : Pole)
    (hp : 0 < C.R.b + p.width) : Concentrated W.sheet (W.nominal i p) :=
  hl.upper_scalar (ps := []) (vs := []) ⟨0,.nil⟩ _ Away.nil (by simp)
    (W.nominal_width i p) (fun _ h => (h (Subsingleton.elim ..)).elim) hp

end WX
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
