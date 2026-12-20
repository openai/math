module

public import OAI.NumberTheory.BSD.RADCOM.C05.Gauss.Projection

/-!
# Small translations of standard Gaussian measure
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal RealInnerProductSpace
open Topology
open ProbabilityTheory

namespace OAI.NumberTheory.BSD.RADCOM.Gauss
public section

private theorem pdf_integrable {f : ℝ → ℝ} (hf : Pleasant f) :
    Integrable (fun x ↦ gaussianPDFReal 0 1 x • f x) := by
  have h : Integrable f (gauss ℝ) := hf.integrable
  rw [gauss_real, gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at h
  simpa only [toReal_gaussianPDF] using h

private theorem shift_lower {f : ℝ → ℝ} (hf : Pleasant f) (h : ∀ x, 0 ≤ f x) (t : ℝ) :
    avg (gauss ℝ) (fun x ↦ (1 + (t*x - t^2/2)) * f x) ≤
      avg (gauss ℝ) (fun x ↦ f (x+t)) := by
  let g (x : ℝ) := (1 + (t*x - t^2/2)) * f x
  have hg : Pleasant g := by unfold g; fun_prop
  have hs : Pleasant (fun x ↦ f (x+t)) := by fun_prop
  rw [avg_eq hg.integrable, avg_eq hs.integrable, gauss_real,
    integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  conv => rhs; rw [← integral_sub_right_eq_self _ t]
  refine integral_mono (pdf_integrable hg) ((pdf_integrable hs).comp_sub_right t) ?_
  intro x
  have hx : gaussianPDFReal 0 1 (x-t) = gaussianPDFReal 0 1 x * Real.exp (t*x-t^2/2) := by
    simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one,
      mul_assoc, ← Real.exp_add]
    ring_nf
  dsimp only [g, smul_eq_mul]
  rw [sub_add_cancel, hx, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by linarith [Real.add_one_le_exp (t*x-t^2/2)]) (gaussianPDFReal_nonneg ..)) (h x)

private theorem shift_one_side {f : ℝ → ℝ} (hf : Pleasant f) {M t : ℝ}
    (h : ∀ x, |f x| ≤ M) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    avg (gauss ℝ) f - 4*t*M ≤ avg (gauss ℝ) (fun x ↦ f (x+t)) := by
  have hg (x) : 0 ≤ f x + M := by linarith [(abs_le.mp (h x)).1]
  have h0 : avg (gauss ℝ) (fun x ↦ (f x + M) - t*(1+x^2)*(2*M)) ≤
      avg (gauss ℝ) (fun x ↦ f (x+t) + M) := by
    refine le_trans ?_ (shift_lower (by fun_prop) hg t)
    refine avg_mono (by fun_prop) (by fun_prop) ?_
    intro x
    have hx : -(t*x - t^2/2) ≤ t*(1+x^2) := by
      nlinarith [mul_nonneg ht (sq_nonneg (x+1/2))]
    have hm : f x + M ≤ 2*M := by linarith [(abs_le.mp (h x)).2]
    linarith [mul_le_mul hx hm (hg x) (by positivity)]
  simp only [avg_pull, gauss_sq_real] at h0
  linarith

theorem avg_shift {f : ℝ → ℝ} (hf : Pleasant f) {M t : ℝ}
    (h : ∀ x, |f x| ≤ M) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    |avg (gauss ℝ) (fun x ↦ f (x+t)) - avg (gauss ℝ) f| ≤ 4*t*M := by
  have hm := shift_one_side hf.neg (fun x ↦ by rw [abs_neg]; exact h x) ht ht'
  simp only [avg_neg] at hm
  rw [abs_le]
  constructor <;> linarith [shift_one_side hf h ht ht']

variable {ι : Type*} [Fintype ι]

theorem avg_shift_dir {f : (ι → ℝ) → ℝ} (hf : Pleasant f) {M t : ℝ}
    (h : ∀ x, |f x| ≤ M) {p : ι → ℝ} (hp : p ⬝ᵥ p = 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    |avg (gauss (ι → ℝ)) (fun x ↦ f (x + t • p)) - avg (gauss (ι → ℝ)) f| ≤ 4*t*M := by
  let g (z : ℝ) := avg (gauss (ι → ℝ)) (fun x ↦ f (replaceProj p x z))
  have he (s : ℝ) :
      avg (gauss (ι → ℝ)) (fun x ↦ f (x + s • p)) = avg (gauss ℝ) (fun z ↦ g (z+s)) := by
    rw [← avg_comp (preserving_replaceProj (E := ℝ) hp) _ (by fun_prop),
        gauss_fubini_symm (by unfold replaceProj; fun_prop)]
    apply avg_congr; intro z
    apply avg_congr; intro x
    congr 1
    ext
    simp only [replaceProj, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h0 : avg (gauss (ι → ℝ)) f = avg (gauss ℝ) g := by simpa using he 0
  rw [he t, h0]
  exact avg_shift (by unfold g replaceProj; fun_prop)
    (fun z ↦ (abs_avg_le (by unfold replaceProj; fun_prop)).trans
      (avg_le (by unfold replaceProj; fun_prop) (fun _ ↦ h _))) ht ht'

/-- Dimension-free translation continuity in TV (coarse constants). -/
theorem avg_shift_pi {f : (ι → ℝ) → ℝ} (hf : Pleasant f) {M ε : ℝ}
    (h : ∀ x, |f x| ≤ M) {u : ι → ℝ} (hu : Real.sqrt (u ⬝ᵥ u) ≤ ε) (hε : ε ≤ 1) :
    |avg (gauss (ι → ℝ)) (fun x ↦ f (x + u)) - avg (gauss (ι → ℝ)) f| ≤ 4*ε*M := by
  let t := Real.sqrt (u ⬝ᵥ u)
  have hM : 0 ≤ M := (abs_nonneg _).trans (h 0)
  refine le_trans (b := 4*t*M) ?_ (by gcongr)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t^2 = u ⬝ᵥ u := Real.sq_sqrt (dot_nonneg u)
  by_cases hz : t = 0
  · have : u = 0 := dotProduct_self_eq_zero.mp (by rw [← ht2,hz]; norm_num)
    simp [hz, this]
  have hp : (t⁻¹ • u) ⬝ᵥ (t⁻¹ • u) = 1 := by
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← ht2]
    field_simp
  simpa only [smul_smul, mul_inv_cancel₀ hz, one_smul] using
    avg_shift_dir hf h hp ht (hu.trans hε)

end
end OAI.NumberTheory.BSD.RADCOM.Gauss
