module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.FourierTransform
public import OAI.NumberTheory.BirchSwinnertonDyer.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.HS
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Group.Integral

/-!
# BV decay

We use the L¹ translation estimate and shifts of the Laplace transform,
giving critical-line decay and then decay on vertical strips for compactly
supported BV tests.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set MeasureTheory

namespace VariationBound

open BSD.P1

variable {f : ℝ → ℂ} {C : ℝ} {z : ℂ}

/-- Integration by parts bound on the imaginary axis (via translations). -/
lemma laplace_le (hf : VariationBound f univ C) (hi : Integrable f) (hz : z.re = 0) :
    ‖z‖ * ‖laplace f z‖ ≤ C := by
  have hd : HasDerivAt (fun t : ℝ ↦ Complex.exp (-z * t) * laplace f z)
      (-z * laplace f z) 0 := by
    have hd : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 0 := by
      simpa using! (Complex.ofRealCLM.hasDerivAt (x := 0))
    simpa using ((hd.const_mul (-z)).cexp.mul_const (laplace f z))
  rw [← norm_neg z, ← norm_mul]
  apply hd.le_of_lip' hf.nonneg
  refine Filter.Eventually.of_forall fun t ↦ ?_
  rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, sub_zero, Real.norm_eq_abs,
    ← laplace_comp_add, ← laplace_sub
      (integrable_laplace_of_re_zero (hi.comp_add_right _) hz)
      (integrable_laplace_of_re_zero hi hz), mul_comm C]
  apply le_trans (norm_laplace_le_of_re_zero _ hz)
  simpa [dist_eq_norm] using hf.integral_dist_add_le t

lemma norm_laplace_le_div (hf : VariationBound f univ C) (hi : Integrable f)
    (hz : z.re = 0) :
    ‖laplace f z‖ ≤ ((∫ x, ‖f x‖) + C) / (1 + ‖z‖) := by
  rw [le_div_iff₀' (by positivity), add_mul, one_mul]
  exact add_le_add (norm_laplace_le_of_re_zero _ hz) (hf.laplace_le hi hz)

/-- The estimate on lines where the real exponential is bounded
on the support. -/
lemma norm_laplace_le_div_of_exp_le {K : ℝ}
    (hf : VariationBound f univ C) (hi : Integrable f) (hK : 0 ≤ K)
    (hs : ∀ x, f x ≠ 0 → Real.exp (z.re * x) ≤ K) :
    ‖laplace f z‖ ≤ K * ((∫ x, ‖f x‖) + 2 * C) / (1 + |z.im|) := by
  let g := fun x ↦ Real.exp (z.re * x) • f x
  have hv : VariationBound g univ (2 * K * C) := hf.exp_smul hi hK hs
  have hle (x) : ‖g x‖ ≤ K * ‖f x‖ := by
    by_cases hx : f x = 0
    · simp [g, hx]
    · simpa only [g, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using
        mul_le_mul_of_nonneg_right (hs x hx) (norm_nonneg (f x))
  have hg : Integrable g := (hi.norm.const_mul K).mono'
    (((continuous_const.mul continuous_id').rexp).aestronglyMeasurable.smul
      hi.aestronglyMeasurable) (Filter.Eventually.of_forall hle)
  have hm : (∫ x, ‖g x‖) ≤ K * ∫ x, ‖f x‖ := by
    rw [← integral_const_mul]
    exact integral_mono hg.norm (hi.norm.const_mul _) hle
  have hL : laplace f z = laplace g (z.im * Complex.I) := by
    simpa [g, Complex.real_smul, add_comm (_ * Complex.I)] using
      (laplace_mul_exp f z.re (z.im * Complex.I)).symm
  rw [hL]
  apply le_trans (hv.norm_laplace_le_div hg (by simp))
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end VariationBound

namespace BSD.P1

open Common
open scoped Matrix Matrix.Norms.Frobenius

variable {G : Type} [Group G] [Finite G]

lemma norm_matrix (r : Irr G) (a : G) : ‖r.matrix a‖ = Real.sqrt r.d := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_of_unitary, Fintype.card_fin]
  rw [← Irr.matrix_inv, ← map_mul, mul_inv_cancel, map_one]

lemma norm_finiteFourier_le_avg [Fintype G] (r : Irr G) (v : G → ℂ) :
    ‖r.fourier v‖ ≤ Real.sqrt r.d * ((Nat.card G : ℝ)⁻¹ * ∑ g, ‖v g‖) := by
  rw [Irr.fourier_apply, norm_smul, norm_inv, Complex.norm_natCast,
    mul_left_comm (Real.sqrt _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans (norm_sum_le _ _)
  simp [norm_smul, norm_matrix, ← Finset.sum_mul, mul_comm (Real.sqrt _)]

lemma norm_finiteFourier_le (r : Irr G) {v : G → ℂ} {C : ℝ} (h : ∀ g, ‖v g‖ ≤ C) :
    ‖r.fourier v‖ ≤ Real.sqrt r.d * C := by
  let := Fintype.ofFinite G
  apply le_trans (norm_finiteFourier_le_avg r v)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Nat.card_eq_fintype_card, inv_mul_le_iff₀ (by positivity)]
  simpa using Finset.sum_le_sum (s := Finset.univ) fun g _ ↦ h g

lemma norm_fourierC_center_le [Fintype G] (r : Irr G) (f : G → ℝ → ℂ) (y : ℝ) :
    ‖fourierC r f (center y)‖ ≤
      Real.sqrt r.d * ((Nat.card G : ℝ)⁻¹ * ∑ g, ∫ x, ‖f g x‖) := by
  apply le_trans (norm_finiteFourier_le_avg r _)
  gcongr with g
  exact norm_laplace_le_of_re_zero _ (by simp)

lemma norm_fourier_center_le [Fintype G] (r : Irr G) (f : G → ℝ → ℝ) (y : ℝ) :
    ‖fourier r f (center y)‖ ≤
      Real.sqrt r.d * ((Nat.card G : ℝ)⁻¹ * ∑ g, ∫ x, ‖f g x‖) := by
  simpa [fourier] using norm_fourierC_center_le r (fun g x ↦ f g x) y

lemma mul_norm_fourierC_center_le (r : Irr G) {f : G → ℝ → ℂ} {C : ℝ}
    (hi : ∀ g, Integrable (f g)) (hv : ∀ g, VariationBound (f g) univ C) (y : ℝ) :
    |y| * ‖fourierC r f (center y)‖ ≤ Real.sqrt r.d * C := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← norm_smul, fourierC, ← map_smul]
  apply norm_finiteFourier_le
  intro g
  rw [Pi.smul_apply, norm_smul,
    show ‖(y : ℂ)‖ = ‖center y - 1 / 2‖ by simp [center]]
  exact (hv g).laplace_le (hi g) (by simp)

lemma mul_norm_fourier_center_le (r : Irr G) {f : G → ℝ → ℝ} {C : ℝ}
    (hi : ∀ g, Integrable (f g)) (hv : ∀ g, VariationBound (f g) univ C) (y : ℝ) :
    |y| * ‖fourier r f (center y)‖ ≤ Real.sqrt r.d * C :=
  mul_norm_fourierC_center_le r (fun g ↦ (hi g).ofReal) (fun g ↦ (hv g).ofReal) y

lemma norm_fourier_center_le_div [Fintype G] (r : Irr G) {f : G → ℝ → ℝ} {C : ℝ}
    (hi : ∀ g, Integrable (f g)) (hv : ∀ g, VariationBound (f g) univ C) (y : ℝ) :
    ‖fourier r f (center y)‖ ≤
      Real.sqrt r.d * (((Nat.card G : ℝ)⁻¹ * ∑ g, ∫ x, ‖f g x‖) + C) / (1 + |y|) := by
  rw [le_div_iff₀' (by positivity), add_mul, one_mul, mul_add]
  exact add_le_add (norm_fourier_center_le r f y)
    (mul_norm_fourier_center_le r hi hv y)

lemma BVTest.laplace_strip_bound {J : Type*} [Finite J] {f : J → ℝ → ℂ}
    (hf : BVTest f) (a b : ℝ) :
    ∃ C > 0, ∀ j (z : ℂ), z.re ∈ Icc a b →
      ‖laplace (f j) z‖ ≤ C / (1 + |z.im|) := by
  obtain ⟨V, hV, hv⟩ := hf.exists_variationBound
  obtain ⟨R, hR, hs⟩ := hf.exists_support
  obtain ⟨B, hb⟩ := (finite_range (fun j ↦ ∫ x, ‖f j x‖)).bddAbove
  let K := Real.exp ((|a| + |b|) * R)
  have hK : 0 < K := Real.exp_pos _
  refine ⟨K * (max B 1 + 2 * V), by positivity, ?_⟩
  intro j z hz
  have he (x) (hx : f j x ≠ 0) : Real.exp (z.re * x) ≤ K := by
    apply Real.exp_le_exp.mpr
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact mul_le_mul
      (abs_le.mpr ⟨by linarith [hz.1, neg_abs_le a, abs_nonneg b],
        by linarith [hz.2, le_abs_self b, abs_nonneg a]⟩)
      (hs j x hx) (abs_nonneg _) (by positivity)
  apply le_trans ((hv j).norm_laplace_le_div_of_exp_le (hf.integrable j) hK.le he)
  gcongr
  exact le_trans (hb (mem_range_self j)) (le_max_left ..)

lemma BVTest.fourierC_strip_bound {f : G → ℝ → ℂ} (hf : BVTest f)
    (r : Irr G) (a b : ℝ) :
    ∃ C > 0, ∀ s : ℂ, s.re ∈ Icc a b →
      ‖fourierC r f s‖ ≤ C / (1 + |s.im|) := by
  obtain ⟨C, hC, h⟩ := hf.laplace_strip_bound (a - 1 / 2) (b - 1 / 2)
  have hd := r.d_pos
  refine ⟨Real.sqrt r.d * C, by positivity, ?_⟩
  intro s hs
  rw [mul_div_assoc]
  apply norm_finiteFourier_le
  intro g
  simpa using h g (s - 1 / 2) (by simpa using hs)

lemma BVTest.fourier_strip_bound {f : G → ℝ → ℝ} (hf : BVTest f)
    (r : Irr G) (a b : ℝ) :
    ∃ C > 0, ∀ s : ℂ, s.re ∈ Icc a b →
      ‖fourier r f s‖ ≤ C / (1 + |s.im|) :=
  hf.ofReal.fourierC_strip_bound r a b

lemma BVTest.fourier_center_bound {f : G → ℝ → ℝ} (hf : BVTest f)
    (r : Irr G) :
    ∃ C > 0, ∀ y : ℝ, ‖fourier r f (center y)‖ ≤ C / (1 + |y|) := by
  obtain ⟨C, hC, h⟩ := hf.fourier_strip_bound r (1 / 2) (1 / 2)
  exact ⟨C, hC, fun y ↦ by simpa using h (center y) (by simp)⟩

end BSD.P1

end OAI.NumberTheory.BirchSwinnertonDyer
