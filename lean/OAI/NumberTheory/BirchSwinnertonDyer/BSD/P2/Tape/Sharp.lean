module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Gain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Part
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Arith.ShiftAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Face

/-!
# Sharpness calculus for an echo

When the entire degree increment is captured at the radix prime,
it transports in width by other primes, and it descends to any
restriction. In fact every restriction from a sharp echo is a
literal quotient. We first approximate it by an epimorphism
at high width, then transport two coprime lower bounds to conclude
that it is epic at each width.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter MeasureTheory
open scoped Topology

namespace BSD.P2.Tape
open H

variable {A : Arith} [Shifts A]

structure Sharp (T : Tape A) (p : Profile) : Prop extends T.Echo p where
  captures (r : Nat.Primes) {w v : ℝ} (h : w ≤ v) (ε : ℝ) (he : 0 < ε) :
    ∃ D, deg (T.slot v p) - deg (T.slot w p) ≤
      (A.shiftP r D).defect (T.slotRadix r w v p) + ε

variable [H.Good A] {T : Tape A} [T.Good] {p q : Profile} {w v u : ℝ}

lemma Echo.defect_slotRadix_le (hp : T.Echo p) (d : Depth A) (r) (h : w ≤ v) :
    d.defect (T.slotRadix r w v p) ≤ deg (T.slot v p) - deg (T.slot w p) := by
  have := hp.iso_generic_slotRadix r h
  exact d.defect_le _

lemma Echo.defect_move (hp : T.Echo p) (d : Depth A) (r s) {w'}
    (h : w ≤ v) (k : v ≤ u) (e : v-w = u-w') :
    d.defect (T.slotRadix r w' u p) ≤
      d.defect (T.slotRadix r w v p) + d.defect (T.slotRadix s v u p) :=
  d.defect_slide (hp.slotRadix_comm r s h k e).symm
    (by rw [hp.mass_slot, hp.mass_slot]) (by rw [hp.mass_slot, hp.mass_slot])

namespace Sharp

variable (hp : T.Sharp p)
include hp

lemma defect_off (r) (h : w ≤ v) {d : Depth A} (off : ∀ D, d.Coprm (A.shiftP r D)) :
    d.defect (T.slotRadix r w v p) = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε he => ?_) (d.defect_nonneg _)
  obtain ⟨D,hD⟩ := hp.captures r h ε he
  have ha := hp.defect_slotRadix_le (d + A.shiftP r D) r h
  rw [Depth.defect_add _ (by rw [hp.mass_slot, hp.mass_slot]) (off D)] at ha
  linarith only [ha, hD]

lemma iso_red_slotRadix (r) (h : w ≤ v) {d : Depth A} (off : ∀ D, d.Coprm (A.shiftP r D)) :
    IsIso (d.redMap (T.slotRadix r w v p)) :=
  d.iso_of_defect_nonpos _ (by rw [hp.mass_slot, hp.mass_slot]) (hp.defect_off r h off).le

lemma degree (w) : deg (T.slot w p) = w * p.nu + T.overtone p := by
  rcases le_total 0 w with hw|hw
  · exact hp.toEcho.deg_slot hw
  refine le_antisymm (le_of_forall_pos_le_add fun ε he => ?_) (hp.deg_slot_ge w)
  let r : Nat.Primes := Classical.ofNonempty
  obtain ⟨s, ne⟩ := exists_ne r
  have k : 0 ≤ -w := neg_nonneg.mpr hw
  obtain ⟨D,hD⟩ := hp.captures r k ε he
  have h := hp.defect_move (A.shiftP r D) r s hw k (show 0-w = -w-0 by ring)
  rw [hp.defect_off s k (A.shiftP_coprm ne.symm D), add_zero] at h
  linarith only [hD, h, hp.defect_slotRadix_le (A.shiftP r D) r hw, hp.deg_slot k, hp.deg_slot le_rfl]

lemma gap_slotRadix (r) (h : w ≤ v) (ε : ℝ) (he : 0 < ε) :
    ∃ D, GapLE ((A.shiftP r D).down _) (imageSubobject (T.slotRadix r w v p)) ε := by
  obtain ⟨D,hD⟩ := hp.captures r h ε he
  have := hp.iso_generic_slotRadix r h
  exact ⟨D, (Depth.gapLE_down_image_iff ..).mpr hD⟩

variable (hq : T.Echo q) (le : q ≤ᵐ[volume] p)
include hq le

private lemma gap_res_high (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ v in atTop, GapLE ⊤ (imageSubobject (T.slotRestrict v p q)) ε := by
  filter_upwards [eventually_ge_atTop q.mu, hq.tendsto_loss_toSlot.eventually (gt_mem_nhds he)]
    with v hv low
  have := hq.iso_generic_toSlot hv
  have := (hq.rational v).bundle_face
  refine ((Depth.gap_image_gen_iso (T.toSlot v q)).weaken low.le).mono le_rfl ?_
  rw [← Subobject.image_comp_epi (faceπ _) (T.toSlot v q), ← eval,
    ← hp.eval_restrict hq le, Subobject.image_comp]
  exact Subobject.push_le_image ..

private lemma push_charge (r) (h : w ≤ v) {d : Depth A} {ε}
    (hc : GapLE (d.down _) (imageSubobject (T.slotRadix r w v p)) ε) :
    GapLE (d.onSub (imageSubobject (T.slotRestrict v p q)))
      ((imageSubobject (T.slotRestrict w p q)).push (T.slotRadix r w v q)) ε := by
  rw [← Subobject.image_comp, hp.slotRestrict_slotRadix hq le r h, Subobject.image_comp,
    ← Subobject.push_top (T.slotRestrict v p q), d.onSub_push, d.onSub_top]
  exact hc.push _

private lemma gap_res (r : Nat.Primes) (w) (ε : ℝ) (he : 0 < ε) :
    ∃ D, GapLE ((A.shiftP r D).down _) (imageSubobject (T.slotRestrict w p q)) ε := by
  obtain ⟨v,h,low⟩ := ((eventually_ge_atTop w).and
    (hp.gap_res_high hq le _ (half_pos he))).exists
  obtain ⟨D,hD⟩ := hp.gap_slotRadix r h _ (half_pos he)
  have := hq.mono_slotRadix r h
  refine ⟨D, (gapLE_push_mono_iff (T.slotRadix r w v q)).mp ?_⟩
  have hh := ((A.shiftP r D).gapLE_onSub_iff.mpr low).trans (hp.push_charge hq le r h hD)
  rw [add_halves] at hh
  refine hh.mono ?_ le_rfl
  rw [← Depth.onSub_top, ← Depth.onSub_push]
  exact Depth.onSub_mono _ le_top

lemma epi_slotRestrict (w) : Epi (T.slotRestrict w p q) := by
  refine Subobject.image_eq_top_iff.mp (top_unique (le_of_gapLE_eps fun ε he => ?_))
  let r : Nat.Primes := Classical.ofNonempty
  obtain ⟨s,ne⟩ := exists_ne r
  obtain ⟨D,hD⟩ := hp.gap_res hq le r w _ (half_pos he)
  obtain ⟨E,hE⟩ := hp.gap_res hq le s w _ (half_pos he)
  simpa only [sup_idem, (A.shiftP_coprm ne.symm D E).down_sup, add_halves] using hD.sup hE

lemma gap_restrict (r) (h : w ≤ v) {d : Depth A} {ε}
    (hc : GapLE (d.down _) (imageSubobject (T.slotRadix r w v p)) ε) :
    GapLE (d.down _) (imageSubobject (T.slotRadix r w v q)) ε := by
  have hh := hp.push_charge hq le r h hc
  rw [Subobject.image_eq_top_iff.mpr (hp.epi_slotRestrict hq le w),
    Subobject.image_eq_top_iff.mpr (hp.epi_slotRestrict hq le v),
    Depth.onSub_top, Subobject.push_top] at hh
  exact hh

lemma restrict : T.Sharp q := by
  refine ⟨hq, ?_⟩
  intro r w v h ε he
  obtain ⟨D,hD⟩ := hp.gap_slotRadix r h ε he
  have := hq.iso_generic_slotRadix r h
  refine ⟨D, (Depth.gapLE_down_image_iff ..).mp ?_⟩
  exact hp.gap_restrict hq le r h hD

lemma defect_restrict (r) (h : w ≤ v) (d : Depth A)
    (hc : d.defect (T.slotRadix r w v p) = (v-w) * p.nu) :
    d.defect (T.slotRadix r w v q) = (v-w) * q.nu := by
  have := hp.iso_generic_slotRadix r h
  have := hq.iso_generic_slotRadix r h
  have hh := hp.gap_restrict hq le r h ((d.gapLE_down_image_iff _ (ε := 0)).mpr
    (by rw [hc, hp.degree, hp.degree]; exact le_of_eq (by ring)))
  have he : (v-w) * q.nu = deg (T.slot v q) - deg (T.slot w q) := by
    rw [(hp.restrict hq le).degree, (hp.restrict hq le).degree]
    ring
  rw [d.gapLE_down_image_iff, add_zero] at hh
  rw [he]
  exact le_antisymm (d.defect_le _) hh

end Sharp

end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer
