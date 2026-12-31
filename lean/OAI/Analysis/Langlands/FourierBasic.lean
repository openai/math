module

public import OAI.Analysis.Langlands.FourierDefs
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Basic operations with Laplace and angular Fourier transforms
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Complex MeasureTheory
open scoped Real

namespace OAI.Analysis.Langlands

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

open Filter
open scoped ComplexConjugate

variable {f g : ℝ → E} {z w : ℂ}

lemma laplace_eq_integral (f : ℝ → E) (z : ℂ) :
    laplace f z = ∫ x : ℝ, exp (z * x) • f x := rfl

lemma angFT_eq_integral (f : ℝ → E) (t : ℝ) :
    angFT f t = ∫ x : ℝ, exp (I * t * x) • f x := rfl

lemma laplace_I_mul (f : ℝ → E) (t : ℝ) : laplace f (I * t) = angFT f t := rfl

lemma norm_laplace_le (f : ℝ → E) (z : ℂ) :
    ‖laplace f z‖ ≤ ∫ x : ℝ, Real.exp (z.re * x) * ‖f x‖ := by
  unfold laplace
  refine (norm_integral_le_integral_norm _).trans ?_
  simp [norm_smul, norm_exp]

lemma norm_angFT_le (f : ℝ → E) (t : ℝ) :
    ‖angFT f t‖ ≤ ∫ x, ‖f x‖ := by simpa [angFT] using norm_laplace_le f (I * t)

@[simp] lemma laplace_zero (f : ℝ → E) : laplace f 0 = ∫ x, f x := by simp [laplace]

@[simp] lemma angFT_zero (f : ℝ → E) : angFT f 0 = ∫ x, f x := by simp [angFT]

lemma laplace_congr_ae (h : f =ᵐ[volume] g) : laplace f = laplace g := by
  ext z
  exact integral_congr_ae (h.mono fun x hx ↦ congrArg (exp (z * x) • ·) hx)

lemma angFT_congr_ae (h : f =ᵐ[volume] g) : angFT f = angFT g :=
  funext fun _ ↦ congrFun (laplace_congr_ae h) _

/-! ### Integrability -/

lemma LaplaceIntegrable.integrable (h : LaplaceIntegrable f z) :
    Integrable (fun x : ℝ ↦ exp (z * x) • f x) := h

lemma LaplaceIntegrable.aestronglyMeasurable (h : LaplaceIntegrable f z) :
    AEStronglyMeasurable f := by
  have hh : Continuous (fun x : ℝ ↦ exp (-(z * x))) := by fun_prop
  refine (hh.aestronglyMeasurable.smul h.integrable.aestronglyMeasurable).congr ?_
  simp [EventuallyEq, smul_smul, ← exp_add]

lemma laplaceIntegrable_iff :
    LaplaceIntegrable f z ↔
    AEStronglyMeasurable f ∧ Integrable (fun x ↦ Real.exp (z.re * x) * ‖f x‖) := by
  constructor
  · intro h
    refine ⟨h.aestronglyMeasurable, ?_⟩
    simpa [norm_smul, norm_exp] using h.integrable.norm
  · rintro ⟨hf, h⟩
    have hh : Continuous (fun x : ℝ ↦ exp (z * x)) := by fun_prop
    apply h.mono' (hh.aestronglyMeasurable.smul hf)
    simp [norm_smul, norm_exp]

lemma LaplaceIntegrable.of_re_eq (h : LaplaceIntegrable f z) (he : w.re = z.re) :
    LaplaceIntegrable f w := by rwa [laplaceIntegrable_iff, he, ← laplaceIntegrable_iff]

@[simp] lemma laplaceIntegrable_zero : LaplaceIntegrable f 0 ↔ Integrable f := by
  simp [LaplaceIntegrable]

@[simp] lemma laplaceIntegrable_I_mul (t : ℝ) : LaplaceIntegrable f (I * t) ↔ Integrable f := by
  rw [← laplaceIntegrable_zero, laplaceIntegrable_iff, laplaceIntegrable_iff]
  simp

lemma LaplaceIntegrable.congr (h : LaplaceIntegrable f z) (he : f =ᵐ[volume] g) :
    LaplaceIntegrable g z :=
  h.integrable.congr (he.mono fun x hx ↦ congrArg (exp (z * x) • ·) hx)

/-! ### Linearity -/

@[simp] lemma laplaceIntegrable_zero_left (z : ℂ) :
    LaplaceIntegrable (fun _ ↦ (0 : E)) z := by simp [LaplaceIntegrable]

@[simp] lemma laplace_zero_left (z : ℂ) :
    laplace (fun _ ↦ (0 : E)) z = 0 := by simp [laplace]

@[simp] lemma angFT_zero_left (t : ℝ) :
    angFT (fun _ ↦ (0 : E)) t = 0 := laplace_zero_left _

lemma LaplaceIntegrable.add (hf : LaplaceIntegrable f z) (hg : LaplaceIntegrable g z) :
    LaplaceIntegrable (fun x ↦ f x + g x) z := by
  simp only [LaplaceIntegrable, smul_add]
  exact hf.integrable.add hg.integrable

lemma laplace_add (hf : LaplaceIntegrable f z) (hg : LaplaceIntegrable g z) :
    laplace (fun x ↦ f x + g x) z = laplace f z + laplace g z := by
  simp only [laplace, smul_add]
  exact integral_add hf hg

lemma angFT_add (hf : Integrable f) (hg : Integrable g) (t : ℝ) :
    angFT (fun x ↦ f x + g x) t = angFT f t + angFT g t :=
  laplace_add ((laplaceIntegrable_I_mul t).2 hf) ((laplaceIntegrable_I_mul t).2 hg)

lemma LaplaceIntegrable.sub (hf : LaplaceIntegrable f z) (hg : LaplaceIntegrable g z) :
    LaplaceIntegrable (fun x ↦ f x - g x) z := by
  simp only [LaplaceIntegrable, smul_sub]
  exact hf.integrable.sub hg.integrable

lemma laplace_sub (hf : LaplaceIntegrable f z) (hg : LaplaceIntegrable g z) :
    laplace (fun x ↦ f x - g x) z = laplace f z - laplace g z := by
  simp only [laplace, smul_sub]
  exact integral_sub hf hg

lemma angFT_sub (hf : Integrable f) (hg : Integrable g) (t : ℝ) :
    angFT (fun x ↦ f x - g x) t = angFT f t - angFT g t :=
  laplace_sub ((laplaceIntegrable_I_mul t).2 hf) ((laplaceIntegrable_I_mul t).2 hg)

lemma LaplaceIntegrable.neg (hf : LaplaceIntegrable f z) :
    LaplaceIntegrable (fun x ↦ -f x) z := by
  simp only [LaplaceIntegrable, smul_neg]
  exact hf.integrable.neg

lemma laplace_neg (f : ℝ → E) (z : ℂ) :
    laplace (fun x ↦ -f x) z = -laplace f z := by simp [laplace, integral_neg]

lemma angFT_neg (f : ℝ → E) (t : ℝ) :
    angFT (fun x ↦ -f x) t = -angFT f t := laplace_neg f _

lemma LaplaceIntegrable.const_smul (c : ℂ) (hf : LaplaceIntegrable f z) :
    LaplaceIntegrable (fun x ↦ c • f x) z := by
  simp only [LaplaceIntegrable, smul_comm _ c]
  exact hf.integrable.smul c

lemma laplace_const_smul (c : ℂ) (f : ℝ → E) (z : ℂ) :
    laplace (fun x ↦ c • f x) z = c • laplace f z := by
  simp only [laplace, smul_comm _ c, integral_smul]

lemma angFT_const_smul (c : ℂ) (f : ℝ → E) (t : ℝ) :
    angFT (fun x ↦ c • f x) t = c • angFT f t := laplace_const_smul c f _

lemma laplace_const_mul (c : ℂ) (f : ℝ → ℂ) (z : ℂ) :
    laplace (fun x ↦ c * f x) z = c * laplace f z := laplace_const_smul c f z

lemma angFT_const_mul (c : ℂ) (f : ℝ → ℂ) (t : ℝ) :
    angFT (fun x ↦ c * f x) t = c * angFT f t := laplace_const_mul c f _

section
variable {ι : Type*} (s : Finset ι) {f : ι → ℝ → E}

lemma laplaceIntegrable_sum (hf : ∀ i ∈ s, LaplaceIntegrable (f i) z) :
    LaplaceIntegrable (fun x ↦ ∑ i ∈ s, f i x) z := by
  simp only [LaplaceIntegrable, Finset.smul_sum]
  exact integrable_finsetSum s hf

lemma laplace_sum (hf : ∀ i ∈ s, LaplaceIntegrable (f i) z) :
    laplace (fun x ↦ ∑ i ∈ s, f i x) z = ∑ i ∈ s, laplace (f i) z := by
  simp only [laplace, Finset.smul_sum]
  exact integral_finsetSum s hf

lemma angFT_sum (hf : ∀ i ∈ s, Integrable (f i)) (t : ℝ) :
    angFT (fun x ↦ ∑ i ∈ s, f i x) t = ∑ i ∈ s, angFT (f i) t :=
  laplace_sum s fun i hi ↦ (laplaceIntegrable_I_mul t).2 (hf i hi)

end

/-! ### Continuous linear maps and conjugation -/

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E →L[ℂ] F)

lemma LaplaceIntegrable.clm (hf : LaplaceIntegrable f z) :
    LaplaceIntegrable (fun x ↦ L (f x)) z := by
  simp only [LaplaceIntegrable, ← map_smul]
  exact L.integrable_comp hf.integrable

variable [CompleteSpace E] [CompleteSpace F]

lemma laplace_clm (hf : LaplaceIntegrable f z) :
    laplace (fun x ↦ L (f x)) z = L (laplace f z) := by
  simp only [laplace, ← map_smul]
  exact L.integral_comp_comm hf.integrable

lemma angFT_clm (hf : Integrable f) (t : ℝ) :
    angFT (fun x ↦ L (f x)) t = L (angFT f t) :=
  laplace_clm L ((laplaceIntegrable_I_mul t).2 hf)

end

lemma laplace_conj (f : ℝ → ℂ) (z : ℂ) :
    laplace (fun x ↦ conj (f x)) z = conj (laplace f (conj z)) := by
  unfold laplace
  rw [← integral_conj]
  simp [← exp_conj]

lemma angFT_conj (f : ℝ → ℂ) (t : ℝ) :
    angFT (fun x ↦ conj (f x)) t = conj (angFT f (-t)) := by
  simp [angFT, laplace_conj]

/-! ### Modulation, dilation, reflection and translation -/

lemma laplace_exp_smul (f : ℝ → E) (w z : ℂ) :
    laplace (fun x ↦ exp (w * x) • f x) z = laplace f (z + w) := by
  simp only [laplace, smul_smul, add_mul, exp_add]

lemma laplaceIntegrable_exp_smul :
    LaplaceIntegrable (fun x ↦ exp (w * x) • f x) z ↔ LaplaceIntegrable f (z + w) := by
  simp only [LaplaceIntegrable, smul_smul, add_mul, exp_add]

lemma angFT_exp_smul (f : ℝ → E) (s t : ℝ) :
    angFT (fun x ↦ exp (I * s * x) • f x) t = angFT f (t + s) := by
  simp only [angFT, laplace_exp_smul, ofReal_add, mul_add]

variable {a : ℝ}

private lemma scale_phase (ha : a ≠ 0) (z : ℂ) (x : ℝ) :
    z / a * ↑(a * x) = z * x := by
  rw [ofReal_mul, ← mul_assoc, div_mul_cancel₀ _ (ofReal_ne_zero.mpr ha)]

lemma laplace_comp_mul_left (ha : a ≠ 0) (f : ℝ → E) (z : ℂ) :
    laplace (fun x ↦ f (a * x)) z = |a|⁻¹ • laplace f (z / a) := by
  unfold laplace
  rw [← abs_inv, ← Measure.integral_comp_mul_left]
  simp only [scale_phase ha]

lemma laplaceIntegrable_comp_mul_left (ha : a ≠ 0) :
    LaplaceIntegrable (fun x ↦ f (a * x)) z ↔ LaplaceIntegrable f (z / a) := by
  unfold LaplaceIntegrable
  symm
  rw [← integrable_comp_mul_left_iff _ ha]
  simp only [scale_phase ha]

lemma angFT_comp_mul_left (ha : a ≠ 0) (f : ℝ → E) (t : ℝ) :
    angFT (fun x ↦ f (a * x)) t = |a|⁻¹ • angFT f (t / a) := by
  simp only [angFT, laplace_comp_mul_left ha, ofReal_div, mul_div_assoc]

lemma laplace_comp_neg (f : ℝ → E) (z : ℂ) :
    laplace (fun x ↦ f (-x)) z = laplace f (-z) := by
  simpa [div_neg] using laplace_comp_mul_left (a := -1) (by simp) f z

lemma laplaceIntegrable_comp_neg :
    LaplaceIntegrable (fun x ↦ f (-x)) z ↔ LaplaceIntegrable f (-z) := by
  simpa [div_neg] using laplaceIntegrable_comp_mul_left (a := -1) (f := f) (z := z) (by simp)

lemma angFT_comp_neg (f : ℝ → E) (t : ℝ) :
    angFT (fun x ↦ f (-x)) t = angFT f (-t) := by simp [angFT, laplace_comp_neg]

private lemma sub_phase (a x : ℝ) (z : ℂ) (v : E) :
    exp (z * a) • (exp (z * ↑(x - a)) • v) = exp (z * x) • v := by
  rw [smul_smul, ← exp_add, ← mul_add, ofReal_sub, add_sub_cancel]

lemma laplace_comp_sub_right (f : ℝ → E) (a : ℝ) (z : ℂ) :
    laplace (fun x ↦ f (x - a)) z = exp (z * a) • laplace f z := by
  symm
  unfold laplace
  rw [← integral_sub_right_eq_self _ a, ← integral_smul]
  simp only [sub_phase]

lemma LaplaceIntegrable.comp_sub_right (h : LaplaceIntegrable f z) (a : ℝ) :
    LaplaceIntegrable (fun x ↦ f (x - a)) z := by
  refine ((h.integrable.comp_sub_right a).smul (exp (z * a))).congr ?_
  exact Eventually.of_forall fun x ↦ sub_phase a x z _

lemma angFT_comp_sub_right (f : ℝ → E) (a t : ℝ) :
    angFT (fun x ↦ f (x - a)) t = exp (I * t * a) • angFT f t :=
  laplace_comp_sub_right f a _

end OAI.Analysis.Langlands
