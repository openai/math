module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Clipper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import OAI.NumberTheory.HeckeWeil.AR.Escape

/-!
# Trimming

Trimming contracts calls at nonnegative strikes and the trimmed pair
distance can be recovered by integrating strikes on just [0,20].
Valuation metric controls loss on calls as well.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep
open OAI.NumberTheory.HeckeWeil AR MeasureTheory

variable {X : Type*} [BT X]

lemma both_nn (x y : X) (s : ℝ) : 0 ≤ both x y s :=
  add_nonneg (call_nonneg ..) (call_nonneg ..)

lemma both_anti (x y : X) : Antitone (both x y) :=
  (antitone_call x y).add (antitone_call y x)

lemma both_cont (x y : X) : Continuous (both x y) :=
  (call_cont x y).add (call_cont y x)

lemma both_dist (x y z w : X) (s : ℝ) :
    |both x y s - both z w s| ≤ 2 * (d1 x z + d1 y w) := by
  unfold both
  rw [add_sub_add_comm, two_mul]
  exact (abs_add_le ..).trans (add_le_add (call_distance ..)
    ((call_distance ..).trans (add_comm ..).le))

lemma both_slope (x y : X) (s t : ℝ) :
    both x y s - both x y t ≤ 2 * (rate X * |s - t|) := by
  unfold both
  rw [add_sub_add_comm, two_mul]
  exact add_le_add (le_of_abs_le (call_slope ..)) (le_of_abs_le (call_slope ..))

lemma via_both {x y : X} (h : both x y 20 = 0) :
    dist x y ^ 2 = 2 * ∫ s in (0:ℝ)..20, both x y s := by
  have a := BT.areaMetric X
  rw [a.dist_sq, ← integral_add (a.integrable ..) (a.integrable ..),
    intervalIntegral.integral_of_le (by norm_num)]
  congr 1
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    Set.Ioc_subset_Ioi_self
  rintro s ⟨hs,hn⟩
  have : 20 ≤ s := le_of_not_gt (fun ht => hn ⟨hs, ht.le⟩)
  exact le_antisymm ((both_anti x y this).trans h.le) (both_nn ..)

lemma both_vanish {x y : X} {s : ℝ}
    (h : shift y (-s) ≤ x) (k : shift x (-s) ≤ y) : both x y s = 0 := by
  rw [both, call_left, call_left, gap_of_le h, gap_of_le k, add_zero]

lemma trim_vanish (x y z : X) : both (trim z x) (trim z y) 20 = 0 := by
  have ht (a b : X) : shift (trim z a) (-20) ≤ trim z b := calc
    _ ≤ shift (shift z 10) (-20) := shift_le_shift_iff.mpr
      (sup_le inf_le_right (monotone_shift z (by norm_num)))
    _ = shift z (-10) := by rw [shift_shift]; norm_num
    _ ≤ _ := le_sup_right
  exact both_vanish (ht ..) (ht ..)

private lemma both_sort (x y z : X) {s : ℝ} (hs : 0 ≤ s) :
    both (x ⊓ z) (y ⊓ z) s + both (x ⊔ z) (y ⊔ z) s ≤ both x y s := by
  unfold both
  linarith [call_sort x z y z s, call_sort y z x z s, call_self_nonneg z hs]

lemma both_trim (x y z : X) {s : ℝ} (hs : 0 ≤ s) :
    both (trim z x) (trim z y) s ≤ both x y s := calc
  _ ≤ both (x ⊓ shift z 10) (y ⊓ shift z 10) s :=
    (le_add_of_nonneg_left (both_nn ..)).trans (both_sort _ _ _ hs)
  _ ≤ _ := (le_add_of_nonneg_right (both_nn ..)).trans (both_sort _ _ _ hs)

lemma d1_trim (x z : X) :
    d1 x (trim z x) ≤ both x z 10 := by
  unfold trim both
  refine (d1_triangle x (x ⊓ shift z 10) _).trans ?_
  rw [add_comm (call ..), d1_of_ge inf_le_left, ← gap_eq, ← call, d1_of_le le_sup_left,
    sup_comm, ← gap_eq_sup, gap_inf_of_le _ _ _ (monotone_shift z (by norm_num)),
    ← call_left]

lemma trim_apart (x y z : X) {Y : Type*} [BT Y] (a b : Y)
    (hd : 0.19^2 ≤ dist a b ^ 2) (hv : both a b 10 = 0)
    (h : ∀ s, |both x y s - both a b s| ≤ 1e-6)
    (hx : both x z = both x y) (hy : both y z = both x y) :
    0.18 ≤ dist (trim z x) (trim z y) := by
  have hv' : both a b 20 = 0 :=
    le_antisymm ((both_anti a b (by norm_num : (10:ℝ) ≤ 20)).trans hv.le) (both_nn ..)
  have ht : both x y 10 ≤ 1e-6 := by
    simpa only [hv, sub_zero] using le_of_abs_le (h 10)
  have hx' := d1_trim x z
  have hy' := d1_trim y z
  rw [hx] at hx'
  rw [hy] at hy'
  have hi : ∀ s, both a b s ≤ both (trim z x) (trim z y) s + 5e-6 := by
    intro s
    linarith [(abs_le.mp (h s)).1,
      le_of_abs_le (both_dist x y (trim z x) (trim z y) s)]
  have hb := (both_cont (trim z x) (trim z y)).intervalIntegrable (μ := volume) 0 20
  have hI := intervalIntegral.integral_mono (by norm_num)
    ((both_cont a b).intervalIntegrable _ _) (hb.add intervalIntegrable_const) hi
  rw [intervalIntegral.integral_add hb intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at hI
  refine le_of_sq_le_sq ?_ dist_nonneg
  rw [via_both (trim_vanish ..)]
  rw [via_both hv'] at hd
  linarith

open Real

lemma trim_close (x y z : X) {u ρ : ℝ} (hu : 0 < u)
    (h : ∀ s ∈ Set.Icc (0:ℝ) 20, both x y s ≤ 2 * (8*u * exp (-s/(4*u))) + 6*ρ) :
    dist (trim z x) (trim z y) ^ 2 ≤ 128*u^2 + 240*ρ := by
  rw [via_both (trim_vanish ..)]
  simp_rw [neg_div, ← div_neg] at h
  have hi : IntervalIntegrable (fun s => 2 * (8*u * exp (s / -(4*u)))) volume 0 20 :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  calc
    _ ≤ 2 * (∫ s in (0:ℝ)..20, 2 * (8*u * exp (s / -(4*u))) + 6*ρ) :=
      mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (by norm_num)
        ((both_cont ..).intervalIntegrable ..) (hi.add intervalIntegrable_const)
        (fun s hs => (both_trim _ _ _ hs.1).trans (h s hs))) (by norm_num)
    _ ≤ _ := by
      have h4 : -(4*u) ≠ 0 := neg_ne_zero.mpr (by positivity)
      rw [intervalIntegral.integral_add hi intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_div exp h4, intervalIntegral.integral_const,
        integral_exp, zero_div, exp_zero, smul_eq_mul, smul_eq_mul]
      linear_combination 128 * u^2 * exp_nonneg (20 / -(4*u))

end OAI.NumberTheory.BSD.RADCOM.Sep
