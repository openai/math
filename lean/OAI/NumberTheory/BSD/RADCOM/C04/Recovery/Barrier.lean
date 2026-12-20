module

public import OAI.NumberTheory.BSD.RADCOM.C04.Recovery.Stripe
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Part
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.BoxBasic
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Wt
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Wt

/-!
# Barrier on reductions

The key barrier lift: in the slot, consider a petal at label Q and
depth d', with a stripe at s intersected in. This intersection is
contained in the anchor image of the tape cone cut at height t if
t ≤ s + β d'. Prove it by extending the slot (and the
intersection!) to a thicker box.

A zonal cone inequality thus transports this cut into a cone on the
target side; send the latter to an outer rib, hence to a petal. Gives
both contact and crossing.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C04.Recovery.Deck
open Sheet Sheet.Arr OAI.NumberTheory.HeckeWeil.AR Filter FA

variable {W : Coh} {E : Curve} {D : Deck W E} {Ps : GoodSet}
  {v : QRow ℕ} {P : E.Point KB} {B : Box}
  {C a β γ t u : ℝ}
  {p : Nat.Primes} {z d : ℝ}
variable [W.Zonal]

attribute [local wt_fwd] Table.Thread.toStable Ordinary.rf

namespace Ordinary
variable (h : D.Ordinary Ps C v a) (hp : p ∈ Ps) (hz : 0 ≤ z)
include h hz
variable (good : E.Good p)
include hp good

lemma anchor_lift (hP : P ∈ E.labels) (hβ : 0 < β) (ht : 0 ≤ t)
    {s} (hs : 0 ≤ s) (hs' : s ≤ B.h) (hd : 0 ≤ d)
    (cmp : (t-s)/β ≤ d) (w : ℝ) :
    ∀ᶠ u in atTop,
      D.stripe p z B s w ⊓ D.tint Ps v p z P d B w ≤
        (D.fam.anchor Ps p z w B u).map (D.red p z v P β (B.band.box t) u) := by
  let H := B.band.box (max t B.h)
  have bh : B ≤ H := Box.le_band_box (le_max_right ..)
  have th : t ≤ H.h := (le_max_left ..).trans (le_max_left ..)
  filter_upwards [h.rf.anchor_epi hp hz w H, h.anchor_pull hp hz hP hβ th w,
    eventually_ge_atTop w] with u e pull le
  have hi := h.stain_le (p:=p) hz hP hβ t H w
  have eq :
      (D.fam.anchor Ps p z w H u).map (D.red p z v P β (B.band.box t) u) =
        D.stain Ps v p z P β t H w :=
    (congrArg _ pull.symm).trans (e.map_comap (by wt))
  rwₒ [← h.rr_stripe_inf hp hz good bh rfl hs' hP, ← h.rf.anchor_res hp hz le bh,
    Arr.map_comp, eq]
  exact map_mono _ (h.stripe_barrier hp hz good hP hβ ht th hs
    (hs'.trans bh.2) hd cmp w)

lemma barrier {A : Box} {Q} {w s d' : ℝ} (hP : P ∈ E.labels) (hQ : Q ∈ E.labels)
    (hβ : 0 < β) (ht : 0 ≤ t) (hs : 0 ≤ s) (hs' : s ≤ B.h)
    (hd : 0 ≤ d) (hd' : 0 ≤ d') (cmp : (t-s)/β ≤ d')
    (Z : Zone (some p))
    (transfer : ∀ᶠ u in atTop, W.part Z ((W.place p).red z (D.fam.T u))
        (D.red p z v Q β (B.band.box t) u) ≤ D.red p z v P β (roof A β d) u)
    {f : W.C.Arr} (_on : f :ₒ D.window p z B w ⟶ D.window p z A w)
    (anchored : ∀ u, w ≤ u → f ⊚ D.fam.anchor Ps p z w B u =
      D.fam.anchor Ps p z w A u) :
    f.map (W.part Z (D.window p z B w)
        (D.stripe p z B s w ⊓ D.tint Ps v p z Q d' B w)) ≤ D.tint Ps v p z P d A w := by
  obtain ⟨u,lift,le,tr,target⟩ :=
    ((h.anchor_lift hp hz good hQ hβ ht hs hs' hd' cmp w).and
      ((eventually_ge_atTop w).and (transfer.and
        (h.anchor_stain hp hz hP hβ (A.h + β*d) A w)))).exists
  apply le_trans (map_mono _ (W.part_mono Z _ lift))
  rwₒ [W.part_map Z ((W.place p).local_red hz _) ((W.place p).local_red hz _)
    (h.rf.anchor_on p z w B u), ← map_comp, anchored u le]
  exact (map_mono _ tr).trans (target.trans (h.stain_le_tint hz hP hβ hd A w))

omit hz in
lemma contact {F : NF} (σ : Sector F (some p)) {Q d' s u l δ}
    (hP : P ∈ E.labels) (hQ : Q ∈ E.labels) (rP : P ∈ E.rational F) (rQ : Q ∈ E.rational F)
    (cl : E.contact σ.lift (P-Q) = l) (hl : 0 < l)
    (hδ : 0 < δ) (ze : z = B.nuLo * δ * l)
    (hs : 0 ≤ s) (su : s ≤ u) (ub : u ≤ B.h) (hd : 0 ≤ d)
    (cmp : u + d + δ ≤ s + d') (w : ℝ) :
    W.part σ.zone (D.window p z B w)
        (D.stripe p z B s w ⊓ D.tint Ps v p z Q d' B w)
      ≤ D.stripe p z B u w ⊔ D.tint Ps v p z P d B w := by
  have zp : 0 < z := ze.symm ▸ mul_pos (mul_pos B.nuLo_pos hδ) hl
  let t := u + d + δ
  have ht : 0 ≤ t := add_nonneg (add_nonneg (hs.trans su) hd) hδ.le
  have on := (W.place p).redArr_on z (h.rf.valid.res B (B.band.box u) w)
  rw [h.stripe_retract hp zp.le good ub hP,
    ← Arr.map_le_iff_le_comap (by rw [on.src]; exact W.part_le_full ..)]
  refine h.barrier hp zp.le good hP hQ zero_lt_one ht hs (su.trans ub) hd
    (by linarith) (by unfold t; linarith) σ.zone ?_ on
    (fun _ le => h.rf.anchor_res hp zp.le le (Box.band_box_le ub))
  refine (h.prime hp).contact σ rfl hP hQ hl (fun v hv => ?_) zp ?_
  · exact (E.contact_congr ((E.rational F).sub_mem rP rQ)
      (hv.trans σ.restr_lift.symm)).trans cl
  · rw [ze, h_roof _ zero_lt_one hd, Band.h_box_of_nonneg _ ht,
      Band.h_box_of_nonneg _ (hs.trans su), Band.band_box]
    unfold t
    ring

end Ordinary
end OAI.NumberTheory.BSD.RADCOM.C04.Recovery.Deck
