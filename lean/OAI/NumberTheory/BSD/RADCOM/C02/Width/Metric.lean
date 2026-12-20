module
public import OAI.NumberTheory.BSD.RADCOM.C02.Tape.Positive
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Squared distance and positive shifts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Tape

namespace PosLat

open MeasureTheory Set

variable {L : Type*} [PosLat L] [Laws L] {x y z : L} {s t : ℝ}

lemma len_congr (h : Same x y) : len x = len y :=
  (len_mono h.1).antisymm (len_mono h.2)

lemma le_inf (h : x ≤ y) (k : x ≤ z) : x ≤ y ⊓ z := (Laws.le_inf_iff ..).mpr ⟨h,k⟩

lemma inf_left (x y : L) : x ⊓ y ≤ x := ((Laws.le_inf_iff ..).mp le_rfl).1

lemma inf_right (x y : L) : x ⊓ y ≤ y := ((Laws.le_inf_iff ..).mp le_rfl).2

lemma sup_le (h : x ≤ z) (k : y ≤ z) : x ⊔ y ≤ z := (Laws.sup_le_iff ..).mpr ⟨h,k⟩

lemma sup_left (x y : L) : x ≤ x ⊔ y := ((Laws.sup_le_iff ..).mp le_rfl).1

lemma sup_right (x y : L) : y ≤ x ⊔ y := ((Laws.sup_le_iff ..).mp le_rfl).2

lemma gap_nonneg (x y : L) : 0 ≤ gap x y := sub_nonneg.mpr (len_mono (inf_left ..))

lemma gap_alt (x y : L) : gap x y = len (x ⊔ y) - len y := by
  unfold gap
  linarith [len_inf_add_sup x y]

lemma gap_mono (h : x ≤ y) (z : L) : gap x z ≤ gap y z := by
  rw [gap_alt, gap_alt]
  exact sub_le_sub (len_mono (sup_le (h.trans (sup_left ..)) (sup_right ..))) le_rfl

lemma gap_anti (x : L) (h : y ≤ z) : gap x z ≤ gap x y :=
  sub_le_sub le_rfl (len_mono (le_inf (inf_left ..) ((inf_right ..).trans h)))

lemma gap_congr (x : L) (h : Same y z) : gap x y = gap x z :=
  (gap_anti x h.2).antisymm (gap_anti x h.1)

lemma gap_of_le (h : x ≤ y) : gap x y = 0 :=
  sub_eq_zero.mpr (len_congr ⟨le_inf le_rfl h, inf_left ..⟩)

lemma gap_skew (x y : L) : gap x y = gap y x + (len x - len y) := by
  have comm (a b : L) : a ⊓ b ≤ b ⊓ a := le_inf (inf_right ..) (inf_left ..)
  unfold gap
  rw [len_congr ⟨comm x y, comm ..⟩]
  ring

lemma rate_nonneg : 0 ≤ rate L := by
  have h := len_mono (le_shift (⊥ : L) zero_le_one)
  simpa [len_shift _ zero_le_one] using h

lemma mono_shift (x : L) (hs : 0 ≤ s) (h : s ≤ t) : shift x s ≤ shift x t := by
  obtain ⟨u,rfl⟩ := exists_add_of_le h
  have hu : 0 ≤ u := by linarith
  exact (le_shift _ hu).trans (shift_shift x hs hu).1

lemma gap_shift (x y : L) (hs : 0 ≤ s) : gap (shift x s) (shift y s) = gap x y := by
  unfold gap
  rw [← len_congr (shift_inf x y hs), len_shift _ hs, len_shift _ hs]
  ring

def curve (x y : L) (t : ℝ) : ℝ := gap x (shift y t)

lemma curve_cont (x y : L) : ContinuousOn (curve x y) (Ici 0) := by
  refine LipschitzOnWith.continuousOn (K := ⟨rate L, rate_nonneg⟩) (.of_dist_le_mul ?_)
  intro s hs t ht
  change _ ≤ rate L * _
  wlog h : s ≤ t generalizing s t
  · rw [dist_comm, dist_comm s]
    exact this t ht s hs (le_of_not_ge h)
  have m := mono_shift y hs h
  unfold curve
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (gap_anti x m)),
    abs_of_nonpos (sub_nonpos.mpr h), gap_skew x, gap_skew x,
    len_shift _ hs, len_shift _ ht]
  linarith [gap_mono m x]

lemma curve_int (x y : L) : IntegrableOn (curve x y) (Ioi 0) := by
  obtain ⟨s, hs, hx⟩ := bd x
  rw [← Ioc_union_Ioi_eq_Ioi hs]
  refine .union (((curve_cont x y).mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self) ?_
  · refine (integrableOn_zero (s := Ioi s)).congr_fun ?_ measurableSet_Ioi
    intro t ht
    exact (gap_of_le (hx.trans ((shift_mono bot_le hs).trans
      (mono_shift y hs (mem_Ioi.mp ht).le)))).symm

lemma curve_transfer (x y : L) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    gap (shift x s) (shift y (s+t)) = curve x y t := by
  rw [add_comm, ← gap_congr _ (shift_shift y ht hs), gap_shift _ _ hs]
  rfl

lemma split (x y : L) (hs : 0 ≤ s) :
    area x y = (∫ t in 0..s, curve x y t) + ∫ t in Ioi (0:ℝ), curve x y (s+t) := by
  have pre : (s + ·) ⁻¹' Ioi s = Ioi 0 := by ext; simp
  rw [← pre, (measurePreserving_add_left volume s).setIntegral_preimage_emb
    (Homeomorph.addLeft s).measurableEmbedding (curve x y),
    intervalIntegral.integral_interval_add_Ioi (curve_int x y)
      ((curve_int x y).mono_set (Ioi_subset_Ioi hs))]
  rfl

lemma area_shift_right (x y : L) (hs : 0 ≤ s) :
    area x (shift y s) = area x y - ∫ t in 0..s, curve x y t := by
  rw [split x y hs, add_sub_cancel_left]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht =>
    gap_congr x (shift_shift y hs (mem_Ioi.mp ht).le)

lemma curve_less (x y : L) (hs : 0 ≤ s) (ht : t ∈ Icc 0 s) :
    curve (shift x s) y (s-t) = curve y x t + ((len x - len y) + t * rate L) := by
  unfold curve
  have h := curve_transfer y x (sub_nonneg.mpr ht.2) ht.1
  rw [sub_add_cancel] at h
  rw [gap_skew, h, len_shift _ hs, len_shift _ (sub_nonneg.mpr ht.2), curve]
  ring

lemma area_shift_left (x y : L) (hs : 0 ≤ s) :
    area (shift x s) y = area x y + (∫ t in 0..s, curve y x t) +
      s * (len x - len y) + (s^2 / 2) * rate L := by
  have tail : (∫ t in Ioi (0:ℝ), curve (shift x s) y (s+t)) = area x y :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht => curve_transfer x y hs (mem_Ioi.mp ht).le
  have flip := intervalIntegral.integral_comp_sub_left (a := 0) (b := s)
    (curve (shift x s) y) s
  rw [sub_self, sub_zero] at flip
  have eqon : EqOn (fun t => curve (shift x s) y (s-t))
      (fun t => curve y x t + ((len x - len y) + t * rate L)) (uIcc 0 s) := by
    rw [uIcc_of_le hs]; exact fun _ ht => curve_less x y hs ht
  rw [split _ _ hs, tail, ← flip, intervalIntegral.integral_congr eqon,
    intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_mul_const, integral_id]
  · ring
  · exact intervalIntegrable_const
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact ((curve_cont y x).mono (by rw [uIcc_of_le hs]; exact Icc_subset_Ici_self)).intervalIntegrable
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

omit [Laws L] in
lemma d2_symm (x y : L) : d2 x y = d2 y x := by unfold d2; ring

lemma d2_shift (x y : L) (hs : 0 ≤ s) :
    d2 (shift x s) y = d2 x y + 2 * s * (len x - len y) + s^2 * rate L := by
  rw [d2, area_shift_left _ _ hs, area_shift_right _ _ hs, d2]
  ring

lemma d2_shift_shift (x y : L) (hs : 0 ≤ s) :
    d2 (shift x s) (shift y s) = d2 x y := by
  rw [d2_shift _ _ hs, d2_symm, d2_shift _ _ hs, len_shift _ hs, d2_symm y]
  ring

lemma area_of_le (h : x ≤ y) : area x y = 0 := by
  unfold area
  exact (setIntegral_congr_fun (g := fun _ => (0 : ℝ)) measurableSet_Ioi fun _ ht =>
    gap_of_le (h.trans (le_shift _ (mem_Ioi.mp ht).le))).trans (integral_zero _ _)

lemma d2_same (h : Same x y) : d2 x y = 0 := by
  simp [d2, area_of_le h.1, area_of_le h.2]

lemma d2_movement (x : L) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    d2 (shift x s) (shift x t) = (s-t)^2 * rate L := by
  rw [d2_shift _ _ hs, d2_symm, d2_shift _ _ ht, d2_same ⟨le_rfl, le_rfl⟩,
    len_shift _ ht]
  ring

end PosLat

end OAI.NumberTheory.BSD.RADCOM.Tape
