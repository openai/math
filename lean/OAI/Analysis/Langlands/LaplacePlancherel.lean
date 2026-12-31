module

import OAI.Analysis.Langlands.Vertical
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion

/-!
# Continuing bilateral Laplace transforms; Plancherel after contour shift

We normalize the bilateral Laplace transform with a plus sign, as in Mellin
transforms after passing to logarithmic coordinates.
-/

namespace OAI.Analysis.Langlands

open MeasureTheory Set Filter
open Complex (I)
open scoped FourierTransform Topology Real

private theorem norm_bound (f : ℝ → ℂ) (x : ℝ) :
    ‖𝓕 f x‖ ≤ ∫ t, ‖f t‖ :=
  VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume (innerₗ ℝ) f x

private theorem norm_sq_lintegral {f : ℝ → ℂ} (hf : Integrable f) {C : ℝ}
    (hb : ∀ x, ‖f x‖ ≤ C) :
    (∫⁻ x, ‖f x‖ₑ ^ 2) = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2) := by
  have hi : Integrable fun x ↦ ‖f x‖ ^ 2 := by
    simp only [sq]
    refine hf.norm.bdd_mul (c := C) hf.norm.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    simpa only [Real.norm_eq_abs, abs_norm] using hb x
  rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ ↦ sq_nonneg _)]
  simp [ENNReal.ofReal_pow]

/-- Plancherel for continuous L¹ functions with L¹ Fourier transform. -/
public theorem lintegral_fourier_enorm_sq {f : ℝ → ℂ} (hc : Continuous f)
    (hf : Integrable f) (hF : Integrable (𝓕 f)) :
    (∫⁻ x, ‖𝓕 f x‖ₑ ^ 2) = ∫⁻ t, ‖f t‖ₑ ^ 2 := by
  have inv := hc.fourierInv_fourier_eq hf hF
  have hb t : ‖f t‖ ≤ ∫ x, ‖𝓕 f x‖ := by
    simpa only [← Real.fourierInv_eq_fourier_neg, inv] using norm_bound (𝓕 f) (-t)
  rw [norm_sq_lintegral hF (norm_bound f), norm_sq_lintegral hf hb]
  refine congrArg ENNReal.ofReal (Complex.ofReal_injective ?_)
  rw [← integral_complex_ofReal, ← integral_complex_ofReal]
  simp only [Complex.ofReal_pow]
  have swap : (∫ x, inner ℂ (𝓕 f x) (𝓕 f x)) =
      ∫ t, inner ℂ (f t) (𝓕⁻ (𝓕 f) t) := by
    simpa only [flip_innerₗ] using! VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip
      (innerSL ℂ) (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner hf hF
  simpa only [inv, inner_self_eq_norm_sq_to_K] using! swap

/-- A bilateral Laplace transform `F`, given by integrating `f` on an initial vertical
line and continued to a strip. Integrability on vertical lines and decay at both
ends of the strip are hypotheses. -/
public structure HasLaplaceStrip (f : ℝ → ℂ) (F : ℂ → ℂ) (a b : ℝ) : Prop where
  continuous : Continuous f
  initial : ∃ c ∈ Icc a b, Integrable (fun x : ℝ ↦ f x * Complex.exp (c * x)) ∧
    ∀ z : ℂ, z.re = c → F z = ∫ x : ℝ, f x * Complex.exp (z * x)
  holomorphic : DifferentiableOn ℂ F {z | z.re ∈ Icc a b}
  integrable : ∀ c ∈ Icc a b, Integrable (fun t : ℝ ↦ F (c + t * I))
  decay : ∀ ε > 0, ∃ T, ∀ z : ℂ, z.re ∈ Icc a b → T ≤ |z.im| → ‖F z‖ ≤ ε

namespace HasLaplaceStrip

variable {f : ℝ → ℂ} {F : ℂ → ℂ} {a b c d : ℝ}

private noncomputable def line (F : ℂ → ℂ) (c : ℝ) : ℝ → ℂ :=
  fun t ↦ F (c + ↑(2 * π * t) * I)

private theorem integrable_line (h : HasLaplaceStrip f F a b)
    (hc : c ∈ Icc a b) : Integrable (line F c) :=
  (h.integrable c hc).comp_mul_left' (show 2 * π ≠ 0 by positivity)

private theorem contour_eq (F : ℂ → ℂ) (c x : ℝ) :
    Complex.exp (-((c : ℂ) * x)) * 𝓕 (line F c) x =
      |(2 * π)⁻¹| • ∫ t : ℝ, Complex.exp (-((c + t * I) * x)) * F (c + t * I) := by
  rw [← Measure.integral_comp_mul_left, Real.fourier_real_eq_integral_exp_smul,
      ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [line, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
  push_cast
  ring_nf

private theorem shift (h : HasLaplaceStrip f F a b)
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) (x : ℝ) :
    Complex.exp (-((c : ℂ) * x)) * 𝓕 (line F c) x =
      Complex.exp (-((d : ℂ) * x)) * 𝓕 (line F d) x := by
  rw [contour_eq, contour_eq]
  obtain ⟨K, hK⟩ : ∃ K, ∀ s ∈ Icc a b, Real.exp (-(s * x)) ≤ K :=
    (isCompact_Icc.bddAbove_image (by fun_prop)).imp fun _ h _ hs ↦ h ⟨_, hs, rfl⟩
  have Kpos : 0 < K := (Real.exp_pos _).trans_le (hK c hc)
  let g : ℂ → ℂ := fun z ↦ Complex.exp (-(z * x))
  have hg (z) (hz : z.re ∈ Icc a b) : ‖g z‖ ≤ K := by
    simpa [g, Complex.norm_exp] using hK z.re hz
  have hi (s) (hs : s ∈ Icc a b) :
      Integrable (fun t : ℝ ↦ g (s + t * I) * F (s + t * I)) :=
    (h.integrable s hs).bdd_mul (by unfold g; fun_prop)
      (.of_forall fun t ↦ hg _ (by simpa using hs))
  have sub := uIcc_subset_Icc hc hd
  refine congrArg _ (vertical_integral_eq (f := fun z ↦ g z * F z)
    (DifferentiableOn.mul (by unfold g; fun_prop)
      (h.holomorphic.mono fun _ hz ↦ sub hz))
    (hi c hc) (hi d hd) ?_)
  intro ε hε
  obtain ⟨T, hT⟩ := h.decay (ε / K) (div_pos hε Kpos)
  refine ⟨T, fun z hz ht ↦ ?_⟩
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (hg z (sub hz)) (norm_nonneg _)).trans
    ((le_div_iff₀' Kpos).mp (hT z (sub hz) ht))

private theorem inversion (h : HasLaplaceStrip f F a b) (hc : c ∈ Icc a b) :
    𝓕 (line F c) = fun x ↦ f x * Complex.exp ((c : ℂ) * x) := by
  obtain ⟨d, hd, hi, he⟩ := h.initial
  let w : ℝ → ℂ := fun x ↦ f x * Complex.exp ((d : ℂ) * x)
  have hw : Continuous w := h.continuous.mul (by fun_prop)
  have init : line F d = 𝓕⁻ w := by
    ext t
    rw [line, he _ (by simp), Real.fourierInv_eq_fourier_neg,
        Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [w, smul_eq_mul]
    rw [mul_left_comm, ← Complex.exp_add]
    push_cast
    ring_nf
  have hwi : Integrable (𝓕 w) := by
    simpa [init, Real.fourierInv_eq_fourier_neg] using (h.integrable_line hd).comp_neg
  ext x
  apply mul_left_cancel₀ (Complex.exp_ne_zero (-((c : ℂ) * x)))
  rw [h.shift hc hd, init, hw.fourier_fourierInv_eq hi hwi]
  simp [w, mul_left_comm, ← Complex.exp_add]

/-- Absolute convergence after shifting to any line in the interior. -/
public theorem integrable_weight (h : HasLaplaceStrip f F a b) (hc : c ∈ Ioo a b) :
    Integrable (fun x : ℝ ↦ f x * Complex.exp (c * x)) := by
  let w (d : ℝ) : ℝ → ℂ := fun x ↦ f x * Complex.exp (d * x)
  have aux (d) (hd : d ∈ Icc a b) (s : Set ℝ)
      (hi : IntegrableOn (fun x : ℝ ↦ Complex.exp (((c : ℂ) - d) * x)) s) :
      IntegrableOn (w c) s := by
    have eq : w c = fun x ↦ w d x * Complex.exp (((c : ℂ) - d) * x) := by
      ext
      simp only [w, mul_assoc, ← Complex.exp_add]
      ring_nf
    have cw : Continuous (w d) := h.continuous.mul (by fun_prop)
    rw [eq]
    have hb := norm_bound (line F d)
    rw [h.inversion hd] at hb
    exact Integrable.bdd_mul hi cw.aestronglyMeasurable (.of_forall hb)
  have hab := (hc.1.trans hc.2).le
  have left := aux a ⟨le_rfl, hab⟩ (Iic 0)
    (integrableOn_exp_mul_complex_Iic (by simpa using hc.1) _)
  have right := aux b ⟨hab, le_rfl⟩ (Ioi 0)
    (integrableOn_exp_mul_complex_Ioi (by simpa using hc.2) _)
  simpa [w] using left.union right

/-- The weighted Plancherel equality on any line in the interior. Frequencies
are measured in turns; this avoids an external normalization factor. -/
public theorem plancherel (h : HasLaplaceStrip f F a b) (hc : c ∈ Ioo a b) :
    (∫⁻ x, ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (2 * c * x))) =
      ∫⁻ t : ℝ, ‖F (c + ↑(2 * π * t) * I)‖ₑ ^ 2 := by
  have ci := Ioo_subset_Icc_self hc
  have cl : Continuous (line F c) :=
    h.holomorphic.continuousOn.comp_continuous
      (show Continuous (fun t : ℝ ↦ (c : ℂ) + ↑(2 * π * t) * I) by fun_prop)
      (fun _ ↦ by simpa using ci)
  refine Eq.trans ?_ (lintegral_fourier_enorm_sq (f := line F c) cl (h.integrable_line ci) ?_)
  · rw [h.inversion ci]
    refine lintegral_congr fun x ↦ ?_
    rw [enorm_mul, mul_pow, mul_assoc, two_mul, Real.exp_add,
        ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ofReal_norm (Complex.exp _)]
    simp [Complex.norm_exp, sq]
  · rw [h.inversion ci]
    exact h.integrable_weight hc

end HasLaplaceStrip

end OAI.Analysis.Langlands
