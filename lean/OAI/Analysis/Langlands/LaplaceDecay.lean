module

public import OAI.Analysis.Langlands.LaplaceVerticalStrips
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Laplace transform of derivatives and polynomial decay
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Complex MeasureTheory
open scoped Real

namespace OAI.Analysis.Langlands

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]


open Topology Filter Set
open scoped ContDiff

variable {f g : ℝ → E} {a b z : ℂ}

lemma laplace_of_hasDerivAt (hd : ∀ x, HasDerivAt f (g x) x)
    (hf : LaplaceIntegrable f z) (hg : LaplaceIntegrable g z) :
    laplace g z = (-z) • laplace f z := by
  rw [neg_smul, ← add_eq_zero_iff_eq_neg, ← laplace_const_smul,
    ← laplace_add hg (hf.const_smul z)]
  refine integral_eq_zero_of_hasDerivAt_of_integrable ?_
    (hg.add (hf.const_smul z)).integrable hf.integrable
  intro x
  simpa [smul_add, mul_smul] using
    (((hasDerivAt_id' x).ofReal_comp).const_mul z).cexp.fun_smul (hd x)

lemma laplace_deriv (hd : Differentiable ℝ f)
    (hf : LaplaceIntegrable f z) (hg : LaplaceIntegrable (deriv f) z) :
    laplace (deriv f) z = (-z) • laplace f z :=
  laplace_of_hasDerivAt (fun x ↦ (hd x).hasDerivAt) hf hg

lemma angFT_deriv (hd : Differentiable ℝ f)
    (hf : Integrable f) (hg : Integrable (deriv f)) (t : ℝ) :
    angFT (deriv f) t = (-(I * t)) • angFT f t :=
  laplace_deriv hd ((laplaceIntegrable_I_mul t).2 hf) ((laplaceIntegrable_I_mul t).2 hg)

lemma laplace_iteratedDeriv {n : ℕ} (hd : ContDiff ℝ n f)
    (hf : ∀ i ≤ n, LaplaceIntegrable (iteratedDeriv i f) z) :
    laplace (iteratedDeriv n f) z = (-z)^n • laplace f z := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hlt : (n : ℕ∞ω) < ↑(n+1) := by exact_mod_cast n.lt_succ_self
    have hl := laplace_deriv (hd.differentiable_iteratedDeriv n hlt)
      (hf n (by omega)) (by rw [← iteratedDeriv_succ]; exact hf _ le_rfl)
    rw [iteratedDeriv_succ, hl, ih (hd.of_le hlt.le) (fun i hi ↦ hf i (by omega)),
      smul_smul, pow_succ']

/-- Decay of the Laplace transform on a closed strip, assuming integrability
through `n` derivatives on the two edge lines. -/
lemma laplace_decay {n : ℕ} (hd : ContDiff ℝ n f)
    (ha : ∀ i ≤ n, LaplaceIntegrable (iteratedDeriv i f) a)
    (hb : ∀ i ≤ n, LaplaceIntegrable (iteratedDeriv i f) b) :
    ∃ C, ∀ z : ℂ, z.re ∈ Icc a.re b.re → (1 + ‖z‖)^n * ‖laplace f z‖ ≤ C := by
  obtain ⟨C, hC⟩ := bounded_laplace (ha 0 (by omega)) (hb 0 (by omega))
  rw [iteratedDeriv_zero] at hC
  obtain ⟨D, hD⟩ := bounded_laplace (ha n le_rfl) (hb n le_rfl)
  refine ⟨2^n * max C D, fun z hz ↦ ?_⟩
  rcases le_total ‖z‖ 1 with h|h
  · exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) n)
      ((hC z hz).trans (le_max_left ..)) (norm_nonneg _) (by positivity)
  · have hl := laplace_iteratedDeriv hd (fun i hi ↦ (ha i hi).of_mem_Icc (hb i hi) hz)
    have hbound := hD z hz
    rw [hl, norm_smul, norm_pow, norm_neg] at hbound
    refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (show 1 + ‖z‖ ≤ 2 * ‖z‖ by linarith) n)
      (norm_nonneg _)).trans ?_
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbound.trans (le_max_right ..)) (by positivity)

lemma laplace_decay_of_compact {n : ℕ} (hd : ContDiff ℝ n f) (hc : HasCompactSupport f)
    (u v : ℝ) :
    ∃ C, ∀ z : ℂ, z.re ∈ Icc u v → (1 + ‖z‖)^n * ‖laplace f z‖ ≤ C := by
  have hci (i : ℕ) : HasCompactSupport (iteratedDeriv i f) := by
    induction i with
    | zero => simpa
    | succ i ih => rw [iteratedDeriv_succ]; exact ih.deriv
  have h (c : ℂ) (i : ℕ) (hi : i ≤ n) : LaplaceIntegrable (iteratedDeriv i f) c :=
    laplaceIntegrable_of_compact (hd.continuous_iteratedDeriv i (by exact_mod_cast hi)) (hci i) _
  exact laplace_decay hd (h u) (h v)

lemma hasDerivAt_angFT (hf : Integrable f) (hx : Integrable (fun x : ℝ ↦ (x : ℂ) • f x))
    (t : ℝ) :
    HasDerivAt (angFT f) (angFT (fun x : ℝ ↦ (I * x) • f x) t) t := by
  have hi : Integrable (fun x : ℝ ↦ (I * x) • f x) := by
    simp only [mul_smul]
    exact hx.smul I
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun (s x : ℝ) ↦ exp (I * s * x) • (I * x) • f x)
    univ_mem (Eventually.of_forall fun s ↦
      ((laplaceIntegrable_I_mul s).2 hf).integrable.aestronglyMeasurable)
    ((laplaceIntegrable_I_mul t).2 hf).integrable
    ((laplaceIntegrable_I_mul t).2 hi).integrable.aestronglyMeasurable ?_ hi.norm ?_).2
  · simp [norm_smul, norm_exp]
  · exact Eventually.of_forall fun x s _ ↦ by
      simpa [mul_smul] using
        ((((hasDerivAt_id' s).ofReal_comp.const_mul I).mul_const (x : ℂ)).cexp.smul_const (f x))

end OAI.Analysis.Langlands
