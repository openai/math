module

public import OAI.NumberTheory.Langlands.CorrInput
public import OAI.Analysis.Langlands.FourierBasic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Quantitative vertical decay for correlation inputs

On the Laplace line `z`, take the difference at a shift by half an oscillation.
Its Laplace norm costs a factor `1 + exp(Re(z) * shift)`, which absorbs the cost of
enlarging the support before estimating the integral norm.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open Analysis.Langlands

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℝ → E}

lemma laplaceIntegrable_of_integrable_compact (hf : Integrable f)
    (hc : HasCompactSupport f) (z : ℂ) : LaplaceIntegrable f z := by
  obtain ⟨B, hb⟩ := hc.isCompact.exists_bound_of_continuousOn
    (f := fun x : ℝ => Complex.exp (z*x)) (by fun_prop)
  unfold LaplaceIntegrable
  apply (hf.norm.const_mul B).mono'
    ((show Continuous (fun x : ℝ => Complex.exp (z*x)) by fun_prop).aestronglyMeasurable.smul
      hf.aestronglyMeasurable)
  refine .of_forall fun x => ?_
  rw [Pi.smul_apply', norm_smul]
  by_cases h : f x = 0
  · simp [h]
  · have hx : x ∈ tsupport f := subset_closure h
    exact mul_le_mul_of_nonneg_right (hb x hx) (norm_nonneg _)

lemma IsCorrInput.laplaceIntegrable (h : IsCorrInput f) (z : ℂ) :
    LaplaceIntegrable f z :=
  laplaceIntegrable_of_integrable_compact h.integrable h.hasCompactSupport z

private lemma exp_bound (s : ℝ) {x R : ℝ} (hx : |x| ≤ R) :
    Real.exp (s*x) ≤ Real.exp (|s| * R) :=
  Real.exp_le_exp.mpr <| calc
    s*x ≤ |s*x| := le_abs_self _
    _ = |s| * |x| := abs_mul ..
    _ ≤ _ := mul_le_mul_of_nonneg_left hx (abs_nonneg _)

/-- Estimate by an exponential bound on support. -/
lemma norm_laplace_le_of_bound {B : ℝ} (hf : Integrable f)
    {z : ℂ} (h : ∀ x, f x ≠ 0 → Real.exp (z.re * x) ≤ B) :
    ‖laplace f z‖ ≤ B * ∫ x, ‖f x‖ := by
  refine (norm_laplace_le f z).trans ?_
  rw [← integral_const_mul]
  apply integral_mono_of_nonneg _ (hf.norm.const_mul B)
  · refine .of_forall fun x => ?_
    by_cases hx : f x = 0
    · simp [hx]
    · exact mul_le_mul_of_nonneg_right (h x hx) (norm_nonneg _)
  · exact .of_forall fun x => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)

lemma norm_laplace_le_radius (hf : Integrable f)
    {R : ℝ} (hr : ∀ x, f x ≠ 0 → |x| ≤ R) (z : ℂ) :
    ‖laplace f z‖ ≤ Real.exp (|z.re| * R) * ∫ x, ‖f x‖ :=
  norm_laplace_le_of_bound hf (fun x hx => exp_bound _ (hr x hx))

open scoped Real

private lemma norm_laplace_half_shift_eq {z : ℂ} (hf : LaplaceIntegrable f z)
    {t : ℝ} (ht : z.im * t = π) :
    ‖laplace (fun x => f x - f (x-t)) z‖ =
      (1 + Real.exp (z.re*t)) * ‖laplace f z‖ := by
  have h : 1 - Complex.exp (z*t) = ↑(1 + Real.exp (z.re*t)) := by
    have h' : z*t = (↑(z.re*t) : ℂ) + π * Complex.I := by
      apply Complex.ext <;> simp [ht]
    rw [h', Complex.exp_add, Complex.exp_pi_mul_I]
    simp
  rw [laplace_sub hf (hf.comp_sub_right t), laplace_comp_sub_right,
      ← one_smul ℂ (laplace f z)]
  rw [smul_smul, mul_one, ← sub_smul, h, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [one_smul]

lemma norm_laplace_le_half_shift (hf : Integrable f)
    {R : ℝ} (hr : ∀ x, f x ≠ 0 → |x| ≤ R)
    {z : ℂ} {t : ℝ} (ht : z.im * t = π) :
    ‖laplace f z‖ ≤ Real.exp (|z.re| * R) * ∫ x, ‖f (x+t) - f x‖ := by
  have hc : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact (K := Set.Icc (-R) R) isCompact_Icc
    exact fun x hx => abs_le.mp (hr x hx)
  have hi := laplaceIntegrable_of_integrable_compact hf hc z
  have heq : (∫ x, ‖f (x+t) - f x‖) = ∫ x, ‖f x - f (x-t)‖ := by
    simpa only [add_sub_cancel_right] using
      (integral_add_right_eq_self (μ := volume) (fun x => ‖f x - f (x-t)‖) t)
  apply le_of_mul_le_mul_left _ (show 0 < 1 + Real.exp (z.re*t) by positivity)
  rw [← norm_laplace_half_shift_eq hi ht, ← mul_assoc, heq]
  apply norm_laplace_le_of_bound (hf.sub (hf.comp_sub_right t))
  intro x hx
  by_cases h : f x = 0
  · have hx' : f (x-t) ≠ 0 := fun e => hx (by simp [e, h])
    calc
      _ = Real.exp (z.re*t) * Real.exp (z.re*(x-t)) := by
        rw [← Real.exp_add, ← mul_add, add_sub_cancel]
      _ ≤ _ := mul_le_mul (le_add_of_nonneg_left zero_le_one)
        (exp_bound _ (hr _ hx')) (Real.exp_pos _).le (by positivity)
  · exact (exp_bound _ (hr _ h)).trans (le_mul_of_one_le_left (by positivity)
      (le_add_of_nonneg_right (Real.exp_pos _).le))

lemma norm_laplace_im_mul_le (hf : Integrable f)
    {R B : ℝ} (hr : ∀ x, f x ≠ 0 → |x| ≤ R)
    (hs : ∀ t, ∫ x, ‖f (x+t) - f x‖ ≤ B * |t|) (z : ℂ) :
    ‖laplace f z‖ * |z.im| ≤ Real.exp (|z.re| * R) * (B * π) := by
  by_cases h : z.im = 0
  · have hB : 0 ≤ B := by
      have := hs 1
      rw [abs_one, mul_one] at this
      exact (integral_nonneg fun _ => norm_nonneg _).trans this
    rw [h, abs_zero, mul_zero]
    positivity
  have ht : z.im * (π / z.im) = π := mul_div_cancel₀ _ h
  apply (le_div_iff₀ (abs_pos.mpr h)).mp
  rw [mul_div_assoc, mul_div_assoc, ← abs_of_pos Real.pi_pos, ← abs_div]
  exact (norm_laplace_le_half_shift hf hr ht).trans
    (mul_le_mul_of_nonneg_left (hs _) (Real.exp_pos _).le)

/-- Quantitative vertical decay via L¹ translates. -/
lemma norm_laplace_decay (hf : Integrable f)
    {R B : ℝ} (hr : ∀ x, f x ≠ 0 → |x| ≤ R)
    (hs : ∀ t, ∫ x, ‖f (x+t) - f x‖ ≤ B * |t|) (z : ℂ) :
    ‖laplace f z‖ ≤ Real.exp (|z.re| * R) * ((∫ x, ‖f x‖) + B * π) / (1 + |z.im|) := by
  rw [le_div_iff₀ (by positivity), mul_add, mul_one, mul_add]
  exact add_le_add (norm_laplace_le_radius hf hr z) (norm_laplace_im_mul_le hf hr hs z)

lemma IsCorrInput.decay (h : IsCorrInput f) (A : ℝ) :
    ∃ C > 0, ∀ z : ℂ, |z.re| ≤ A → ‖laplace f z‖ ≤ C / (1 + |z.im|) := by
  obtain ⟨R, hR, hr⟩ := h.radius
  obtain ⟨B, hB, hs⟩ := h.shift
  have hn : 0 < (∫ x, ‖f x‖) + B * π :=
    add_pos_of_nonneg_of_pos (integral_nonneg fun _ => norm_nonneg _) (by positivity)
  refine ⟨Real.exp (A*R) * _, mul_pos (Real.exp_pos _) hn, fun z hz => ?_⟩
  refine (norm_laplace_decay h.integrable hr hs z).trans ?_
  have he : Real.exp (|z.re| * R) ≤ Real.exp (A * R) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hz hR.le)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he hn.le) (by positivity)

end OAI.NumberTheory.Langlands
