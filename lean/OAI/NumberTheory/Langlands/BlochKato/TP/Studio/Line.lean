module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RapidLT
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import OAI.Analysis.Langlands.AngularFourierInversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Inversion on vertical lines
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Analysis.Langlands

open Real (exp)
open scoped ContDiff

open MeasureTheory
open scoped Real

def vert (a t : ℝ) : ℂ := Complex.I * t + a

@[simp] theorem vert_re (a t : ℝ) : (vert a t).re = a := by simp [vert]
@[simp] theorem vert_im (a t : ℝ) : (vert a t).im = t := by simp [vert]

def LTBound (g : ℂ → ℂ) (a : ℝ) (k : ℕ) (C : ℝ) : Prop :=
  ∀ z : ℂ, z.re = a → (max 1 ‖z‖)^k * ‖g z‖ ≤ C

variable {g : ℂ → ℂ} {a C : ℝ} {k j : ℕ} {f : ℝ → ℂ}

theorem LTBound.nonneg (h : LTBound g a k C) : 0 ≤ C :=
  le_trans (by positivity) (h _ (Complex.ofReal_re _))

theorem LTBound.lower (h : LTBound g a k C) (hj : j ≤ k) :
    LTBound g a j C :=
  fun z hz => (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (le_max_left ..) hj) (norm_nonneg _)).trans (h z hz)

theorem LTBound.on_vert (h : LTBound g a 2 C) (t : ℝ) :
    ‖g (vert a t)‖ ≤ (1+t^2)⁻¹ * (2*C) := by
  rw [← div_eq_inv_mul, le_div_iff₀ (by positivity), mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h _ (vert_re a t)) (by norm_num : (0:ℝ) ≤ 2))
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have ht := Complex.abs_im_le_norm (vert a t)
  rw [vert_im] at ht
  rw [two_mul]
  exact add_le_add (one_le_pow₀ (le_max_left ..))
    (sq_le_sq.mpr ((ht.trans (le_max_right ..)).trans (le_abs_self _)))

private theorem ang (f : ℝ → ℂ) (a : ℝ) :
    angFT (fun x => Complex.exp (a*x) • f x) = fun t => laplace f (vert a t) :=
  funext fun _ => laplace_exp_smul ..

theorem LTBound.integrable (h : LTBound (laplace f) a 2 C) :
    Integrable (fun t => laplace f (Studio.vert a t)) :=
  (integrable_inv_one_add_sq.mul_const (2*C)).mono'
    (by rw [← ang]; exact (continuous_angFT _).aestronglyMeasurable)
    (Filter.Eventually.of_forall h.on_vert)

theorem vert_inversion (h : LaplaceIntegrable f a)
    (hi : Integrable (fun t => laplace f (vert a t))) (hc : Continuous f) (x : ℝ) :
    angFT (fun t => laplace f (vert a t)) (-x) =
      (2*π) • (Complex.exp (a*x) • f x) := by
  rw [← ang] at hi ⊢
  exact angFT_inversion h.integrable hi (by fun_prop)

theorem LTBound.pointwise (h : LTBound (laplace f) a 2 C)
    (hf : LaplaceIntegrable f a) (hc : Continuous f) (x : ℝ) :
    exp (a*x) * ‖f x‖ ≤ C := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*π)
  have hz := norm_angFT_le (fun t => laplace f (vert a t)) (-x)
  rw [vert_inversion hf h.integrable hc, norm_smul, norm_smul,
    Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2*π), Complex.norm_exp] at hz
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero] at hz
  refine hz.trans ((integral_mono h.integrable.norm
    (integrable_inv_one_add_sq.mul_const _) h.on_vert).trans ?_)
  rw [integral_mul_const, integral_univ_inv_one_add_sq]
  exact le_of_eq (by ring)

variable {w : ℝ → ℝ} {δ : ℝ}

/-- Control j-jet on one side by frequency decay through j+2. -/
theorem Rapid.ofVert (hf : Rapid w f) (hδ : 0 < δ) (hw : tilt a δ ≤ w)
    (h : LTBound (laplace f) a (j+2) C) :
    JetBound (fun x => a*x) j f C := by
  refine ⟨hf.smooth, fun {k} hk => ?_⟩
  have li : LaplaceIntegrable (iteratedDeriv k f) a :=
    (hf.derivative k).li hδ hw
  refine LTBound.pointwise ?_ li (hf.derivative k).smooth.continuous
  intro z hz
  rw [hf.lt_iter hδ (hz.symm ▸ hw), norm_mul, norm_pow, norm_neg, ← mul_assoc]
  apply le_trans _ (h z hz)
  rw [add_comm j, pow_add]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (norm_nonneg z) (le_max_right ..) k).trans
      (pow_le_pow_right₀ (le_max_left ..) hk)) (sq_nonneg _)) (norm_nonneg _)

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
