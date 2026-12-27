module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Loud
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Arith.ShiftAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spec

/-!
# Duration bounds

The lower duration bound for slot radix comes straight from the
digit rule. We include the transfer principle to smaller profiles
for both bounds; for the upper bound itself see the triangle calculation.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter MeasureTheory

namespace BSD.P2.Tape
open H

variable {A : Arith} [Shifts A] [H.Good A] (T : Tape A) [T.Good]
variable {w v : ℝ}

private lemma red_slotRadix_zero_active (B : FreqBox) (t : Tint) (r)
    (act : B.Active r w) (h : w ≤ v)
    {d : Depth A} (hd : d ≤ A.shiftP r (B.digitDur r (v-w))) :
    d.redMap (T.slotRadix r w v (B.chorus t)) = 0 := by
  have : Epi (d.redMap (T.eval w (B.chorus t))) := by
    have := T.iso_red_toSlot_chorus B t act hd
    rw [eval, Depth.redMap_comp]
    infer_instance
  rw [← cancel_epi (d.redMap (T.eval w (B.chorus t))), comp_zero, ← Depth.redMap_comp,
    (T.spoken_chorus B t).eval_slotRadix r h, eval, Depth.redMap_comp, Depth.redMap_comp,
    ← Category.assoc]
  refine (congrArg (· ≫ d.redMap (T.toSlot v (B.chorus t))) ?_).trans zero_comp
  rw [← Subobject.image_le_kernel_iff, Depth.kernel_redMap_faceπ, T.kernel_chorus,
    Depth.redMap_image, T.image_radix r h]
  exact T.spec_digit_whole r B t (sub_le_self _ act.pos.le) hd

lemma red_slotRadix_zero_chorus (B : FreqBox) (t : Tint) (r)
    (h : w ≤ v) {d : Depth A} (hd : d ≤ A.shiftP r (B.digitDur r (v-w))) :
    d.redMap (T.slotRadix r w v (B.chorus t)) = 0 := by
  obtain ⟨q,n⟩ := exists_ne r
  let w' := max w (B.h * logPeriod r)
  let u := w' + (v-w)
  have act : B.Active r w' := le_max_right ..
  have k : v ≤ u := by
    have : w ≤ w' := le_max_left ..
    unfold u; linarith
  have he : v-w = u-w' := by unfold u; ring
  have hp := T.sharp_chorus B t
  have := hp.iso_red_slotRadix q k (fun D => (A.shiftP_coprm n.symm _ D).of_le_left hd)
  rw [← cancel_mono (d.redMap (T.slotRadix q v u (B.chorus t))), zero_comp, ← Depth.redMap_comp,
    hp.slotRadix_comm r q h k he, Depth.redMap_comp,
    T.red_slotRadix_zero_active B t r act (show w' ≤ u by linarith) (by rw [← he]; exact hd),
    comp_zero]

lemma red_slotRadix_zero_pulse (B : FreqBox) (F : Level) (g : F.G) (r)
    (h : w ≤ v) {d : Depth A} (hd : d ≤ A.shiftP r (B.digitDur r (v-w))) :
    d.redMap (T.slotRadix r w v (B.pulse F g)) = 0 := by
  rw [← B.chorus_single]
  exact T.red_slotRadix_zero_chorus B _ r h hd

variable {T} {p q : Profile}

lemma Spoken.vanish_restrict (hp : T.Spoken p) (hq : T.Echo q) (le : q ≤ᵐ[volume] p)
    (r) (h : w ≤ v) (d : Depth A) (hz : d.redMap (T.slotRadix r w v p) = 0) :
    d.redMap (T.slotRadix r w v q) = 0 := by
  have := hp.sharp.epi_slotRestrict hq le w
  rw [← cancel_epi (d.redMap (T.slotRestrict w p q)), comp_zero, ← Depth.redMap_comp,
    hp.slotRestrict_slotRadix hq le r h, Depth.redMap_comp, hz, zero_comp]

lemma Spoken.loss_restrict (hp : T.Spoken p) (hq : T.Echo q) (le : q ≤ᵐ[volume] p)
    (r) (h : w ≤ v) (d : Depth A)
    (hc : deg (Limits.kernel (d.redMap (T.slotRadix r w v p))) = (v-w)*p.nu) :
    deg (Limits.kernel (d.redMap (T.slotRadix r w v q))) = (v-w)*q.nu := by
  rw [← Depth.defect_eq] at *
  exact hp.sharp.defect_restrict hq le r h d hc

end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer
