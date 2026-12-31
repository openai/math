module

import Mathlib.RingTheory.WittVector.Complete
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.DigitImpl.Stage
import OAI.NumberTheory.Langlands.AinfMap
import OAI.NumberTheory.Langlands.TeichMul

/-!
# Rectangular vanishing and scalar compatibility
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open DigitRing MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace

namespace DigitImpl

open ArithmeticGeometry.Langlands Langlands

attribute [local instance 1] digitQp

variable {p : ℕ} [Fact p.Prime] {A : Type 1} [NormedCommRing A]
  [NormedAlgebra (Cp p) A] [NormPowClass A] [NormOneClass A]
  [CompleteSpace A] [IsUltrametricDist A]
local notation "F" => unitBall (Tilt p A)
local notation "K" => Tilt p (Cp p)
local notation "W" => Ainf p A
local notation "C" => AinfC p
local notation "L" => Real.log p
local notation "ι" => algebraMap C W

lemma dvd_step {R : Type*} [CommRing R] [CharP R p] [PerfectRing R p]
    (k : ℕ) (x y : WittVector p R) :
    (p : WittVector p R)^k ∣ x-y ↔ ∀ i < k, x.digit i = y.digit i := by
  rw [← Ideal.mem_span_singleton, WittVector.mem_span_p_pow_iff_le_coeff_eq_zero,
    ← WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero]
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  rw [← WittVector.digit_pow, ← WittVector.digit_pow, ← Witt.pfrobEquiv_pow_apply,
    ← Witt.pfrobEquiv_pow_apply]
  exact (AG.pfrobEquiv R p ^ i).injective.eq_iff

local notation "η" => algebraMap (unitBall K) F

lemma map_apply (x : C) : ι x = WittVector.map (η) x := rfl

lemma boxNorm {r : ℚ} (hr : 0 ≤ r) :
    ‖(boxTilt p r).val‖ = Real.exp (-(r * L)) := by
  rw [boxTilt_val p hr, Tilt.norm_scale, pRad, Real.rpow_def_of_pos (pp p), mul_neg,
    mul_comm (Real.log p)]

lemma digit_smul (r : ℚ) (x : W) (i : ℕ) :
    (boxBracket p r • x).digit i = η (boxTilt p r) * x.digit i := by
  rw [Algebra.smul_def, map_apply, boxBracket_eq, WittVector.map_teichmuller,
    WittVector.digit_teichmuller_mul]

lemma scaled (z : unitBall K) (x : F) :
    (η z * x).val = z.val • x.val :=
  (Algebra.smul_def _ _).symm

lemma bound_smul {r : ℚ} (hr : 0 ≤ r) (x : W) (k : ℕ) (b : ℝ) :
    Bound k (boxBracket p r • x) (r*L + b) ↔ Bound k x b := by
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  rw [digit_smul]
  change Grade (η (boxTilt p r) * x.digit i).val _ ↔ Grade (x.digit i).val _
  rw [Grade, scaled, norm_smul, boxNorm hr, neg_add, Real.exp_add,
    mul_le_mul_iff_right₀ (Real.exp_pos _)]
  exact Iff.rfl

lemma bound_congr {k : ℕ} {x y : W} (h : (p : W)^k ∣ x-y) (b : ℝ) :
    Bound k x b ↔ Bound k y b :=
  forall_congr' fun i => forall_congr' fun hi => by rw [(dvd_step _ _ _).mp h i hi]

lemma divide_scalar (z : unitBall K) (x : F) (hx : ‖x‖ ≤ ‖z‖) : η z ∣ x := by
  change ‖x.val‖ ≤ ‖z.val‖ at hx
  by_cases hz : z.val = 0
  · rw [hz, norm_zero, norm_le_zero_iff] at hx
    rw [show x = 0 by exact Subtype.ext hx]
    exact dvd_zero _
  have hp := norm_pos_iff.mpr hz
  refine ⟨⟨z.val⁻¹ • x.val, ?_⟩, Subtype.ext ?_⟩
  · change ‖_‖ ≤ 1
    rwa [norm_smul, norm_inv, inv_mul_le_iff₀ hp, mul_one]
  · rw [scaled]
    exact (smul_inv_smul₀ hz _).symm

lemma bound_rect (r : ℚ) (x : W) (k : ℕ) :
    Bound k x (r*L) ↔ x ∈ (boxRect p k r).map (ι) := by
  rw [boxRect, boxPair, Ideal.map_span, Set.image_insert_eq, Set.image_singleton,
    map_pow, map_natCast, Ideal.mem_span_pair]
  rcases le_total r 0 with hr|hr
  · rw [boxBracket_nonpos p hr, map_one]
    exact iff_of_true ((bound_zero k x).mono <|
        mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hr) (lp p).le)
      ⟨0,x, by simp⟩
  constructor
  · intro h
    have hd (i : ℕ) (hi : i < k) : η (boxTilt p r) ∣ x.digit i :=
      divide_scalar _ _ (by change _ ≤ ‖(boxTilt p r).val‖; rw [boxNorm hr]; exact h i hi)
    choose! z hz using hd
    obtain ⟨b,hb⟩ := WittVector.exists_digit (p := p) z
    have hd' : (p : W)^k ∣ x - boxBracket p r • b := by
      rw [dvd_step]
      intro i hi
      rw [digit_smul, hb, ← hz i hi]
    obtain ⟨a,ha⟩ := hd'
    exact ⟨a,b, by rw [mul_comm b, ← Algebra.smul_def, mul_comm a, ← ha, sub_add_cancel]⟩
  · rintro ⟨a,b,h⟩
    rw [mul_comm b, ← Algebra.smul_def] at h
    rw [bound_congr (y := boxBracket p r • b) (by rw [← h, add_sub_cancel_right]; exact dvd_mul_left ..)]
    rw [← add_zero (r*L), bound_smul hr]
    exact bound_zero k b

lemma gw_zero_apply (x : W) :
    gw 0 x = (Ainf.theta p A x).val := by
  change (Ainf.thetaIterate p A _ _).val = _
  rw [Ainf.thetaIterate_zero]

lemma gw_box_one :
    gw 0 (ι (boxBracket p 1)) = p := by
  rw [gw_zero_apply, Ainf.theta_algebraMap]
  change algebraMap (Cp p) A (Ainf.theta p (Cp p) (boxBracket p 1)).val = _
  rw [boxBracket_eq, Ainf.theta_teichmuller, Tilt.coe_sharpInt, boxTilt_val p zero_le_one,
    Tilt.scale_one, Tilt.sharp_pFlat, map_natCast]

local notation "U" => (p : W) - ι (boxBracket p 1)

lemma gw_uniform : gw 0 (U) = 0 := by rw [map_sub, map_natCast, gw_box_one, sub_self]

lemma gw_grade_box {r : ℚ} (hr : 0 ≤ r) :
    Grade (gw 0 (ι (boxBracket p r))) (r*L) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (r : ℝ)
  apply Bound.grade (k := k)
  · rw [Algebra.algebraMap_eq_smul_one, ← add_zero (r*L), bound_smul hr]
    exact bound_zero k 1
  · exact mul_le_mul_of_nonneg_right hk.le (lp p).le

private lemma decomp {r : ℚ} (h1 : r ≤ 1) {x : W}
    (hg : Grade (gw 0 x) (r*L)) :
    ∃ a b, a*(U) + b*ι (boxBracket p r) = x := by
  have hx : Bound 1 x (r*L) := by
    rwa [bound_one_iff x (mul_le_of_le_one_left (lp p).le (by exact_mod_cast h1))]
  rw [bound_rect, boxRect, boxPair, pow_one, Ideal.map_span, Set.image_insert_eq,
    Set.image_singleton, map_natCast, Ideal.mem_span_pair] at hx
  obtain ⟨a,b,rfl⟩ := hx
  obtain ⟨z,hz⟩ := boxBracket_dvd p h1
  exact ⟨a, b+a*ι z, by rw [hz, map_mul]; ring⟩

private lemma decomp_ind {r : ℚ} {x : W}
    (hg : Grade (gw 0 x) (r*L)) (n : ℕ) (hn : r ≤ n) :
    ∃ a b, a*(U) + b*ι (boxBracket p r) = x := by
  induction n generalizing r x with
  | zero => exact decomp (by push_cast at hn; linarith) hg
  | succ n ih =>
    rcases le_total r 1 with h1|h1
    · exact decomp h1 hg
    obtain ⟨a,y,rfl⟩ := decomp (r := 1) le_rfl
      (hg.mono (mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (lp p).le))
    have hy : Grade (gw 0 y) (↑(r-1)*L) := by
      rw [map_add, map_mul, gw_uniform, mul_zero, zero_add, map_mul, gw_box_one, mul_comm] at hg
      rw [← grade_mul_p (p := p) _ 1, pow_one, Rat.cast_sub, Rat.cast_one,
        Nat.cast_one, sub_mul, add_sub_cancel]
      exact hg
    obtain ⟨b,c,rfl⟩ := ih hy (by push_cast at hn; linarith)
    have e := boxBracket_add p (sub_nonneg.mpr h1) zero_le_one
    rw [sub_add_cancel] at e
    exact ⟨a+b*ι (boxBracket p 1), c, by rw [e,map_mul]; ring⟩

lemma grade_rect (r : ℚ) (x : W) :
    Grade (gw 0 x) (r*L) ↔
      x ∈ (boxPair ((p : C) - boxBracket p 1) (boxBracket p r)).map (ι) := by
  rw [boxPair, Ideal.map_span, Set.image_insert_eq, Set.image_singleton,
    map_sub, map_natCast, Ideal.mem_span_pair]
  constructor
  · intro h
    obtain ⟨n,hn⟩ := exists_nat_gt r
    exact decomp_ind h n hn.le
  · rcases le_total r 0 with hr | hr
    · exact fun _ => (gw_integral 0 x).mono
        (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hr) (lp p).le)
    · rintro ⟨a,b,rfl⟩
      rw [map_add, map_mul, gw_uniform, mul_zero, zero_add, map_mul]
      simpa only [zero_add] using (gw_integral 0 b).mul (gw_grade_box hr)

lemma phi_map (x : C) (i : ℤ) :
    (Witt.frob ^ i) (ι x) = ι ((Witt.frob ^ i) x) := by
  have aux (x : C) (n : ℕ) :
      (Witt.frob ^ n) (ι x) = ι ((Witt.frob ^ n) x) := by
    rw [map_apply, map_apply, ← zpow_natCast, ← zpow_natCast, Witt.frob_zpow,
      Witt.frob_zpow, zpow_natCast, zpow_natCast]
    ext j : 1
    rw [Witt.coeff_congr, WittVector.map_coeff, WittVector.map_coeff, Witt.coeff_congr,
      Witt.pfrobEquiv_pow_apply, Witt.pfrobEquiv_pow_apply, map_pow]
  cases i with
  | ofNat n => exact aux x n
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc]
    apply (Witt.frob ^ (n+1)).injective
    rw [aux]
    exact ((Witt.frob ^ (n+1)).apply_symm_apply (ι x)).trans
      (congrArg (ι) ((Witt.frob ^ (n+1)).apply_symm_apply x).symm)

lemma gw_map (x : C) (i : ℤ) :
    gw i (ι x) = algebraMap (Cp p) A (gw i x) := by
  change (Ainf.theta p A ((Witt.frob ^ i) (ι x))).val = _
  rw [phi_map, Ainf.theta_algebraMap]
  rfl

lemma bound_phi (x : W) (k : ℕ) (b : ℝ) :
    Bound k (Witt.frob x) (p*b) ↔ Bound k x b := by
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  rw [Witt.digit_frob]
  exact grade_pow_iff (x := (x.digit i).val) (Fact.out : p.Prime).ne_zero

lemma dvd_one (x y : W) :
    (p : W) ∣ x-y ↔ x.coeff 0 = y.coeff 0 := by
  simpa [WittVector.digit_zero_eq] using dvd_step 1 x y

lemma phi_mod (x : W) :
    (p : W) ∣ Witt.frob x - x ^ p := by
  rw [dvd_one, Witt.coeff_frob]
  exact (map_pow WittVector.constantCoeff x p).symm

end DigitImpl
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
