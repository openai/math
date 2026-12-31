module

public import OAI.Analysis.Langlands.FourierBasic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Laplace transform on vertical strips
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Complex MeasureTheory
open scoped Real

namespace OAI.Analysis.Langlands

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]


open Topology Filter Set

variable {f : ℝ → E} {a b z : ℂ}

/-- Absolute integrability at the endpoints gives common domination
on the vertical strip. -/
lemma laplace_bound_strip (ha : LaplaceIntegrable f a) (hb : LaplaceIntegrable f b) :
    ∃ w : ℝ → ℝ, Integrable w ∧
      ∀ z : ℂ, z.re ∈ Icc a.re b.re → ∀ x : ℝ, ‖exp (z * x) • f x‖ ≤ w x := by
  refine ⟨_, ha.integrable.norm.add hb.integrable.norm, ?_⟩
  rintro z ⟨h1, h2⟩ x
  rcases le_total x 0 with hx | hx
  · refine le_add_of_le_of_nonneg ?_ (norm_nonneg _)
    simp only [norm_smul, norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right h1 hx)) (norm_nonneg _)
  · refine le_add_of_nonneg_of_le (norm_nonneg _) ?_
    simp only [norm_smul, norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    gcongr

lemma LaplaceIntegrable.of_mem_Icc (ha : LaplaceIntegrable f a) (hb : LaplaceIntegrable f b)
    (hz : z.re ∈ Icc a.re b.re) : LaplaceIntegrable f z := by
  obtain ⟨w, hw, h⟩ := laplace_bound_strip ha hb
  have hc : Continuous (fun x : ℝ ↦ exp (z * x)) := by fun_prop
  exact hw.mono' (hc.aestronglyMeasurable.smul ha.aestronglyMeasurable)
    (Eventually.of_forall (h z hz))

lemma continuousOn_laplace (ha : LaplaceIntegrable f a) (hb : LaplaceIntegrable f b) :
    ContinuousOn (laplace f) {z | z.re ∈ Icc a.re b.re} := by
  obtain ⟨w, hw, h⟩ := laplace_bound_strip ha hb
  exact continuousOn_of_dominated
    (fun _ hz ↦ (ha.of_mem_Icc hb hz).integrable.aestronglyMeasurable)
    (fun _ hz ↦ Eventually.of_forall (h _ hz)) hw
    (Eventually.of_forall fun x ↦ by fun_prop)

lemma bounded_laplace (ha : LaplaceIntegrable f a) (hb : LaplaceIntegrable f b) :
    ∃ C, ∀ z : ℂ, z.re ∈ Icc a.re b.re → ‖laplace f z‖ ≤ C := by
  obtain ⟨w, hw, h⟩ := laplace_bound_strip ha hb
  exact ⟨_, fun z hz ↦ norm_integral_le_of_norm_le hw (Eventually.of_forall (h z hz))⟩

lemma eventually_laplaceIntegrable (ha : LaplaceIntegrable f a) (hb : LaplaceIntegrable f b)
    (hz : z.re ∈ Ioo a.re b.re) :
    ∀ᶠ s in 𝓝 z, LaplaceIntegrable f s :=
  ((continuous_re.tendsto z).eventually (Icc_mem_nhds hz.1 hz.2)).mono
    fun _ h ↦ ha.of_mem_Icc hb h

private lemma derivative_aux (hz : ∀ᶠ s in 𝓝 z, LaplaceIntegrable f s) :
    LaplaceIntegrable (fun x ↦ (x : ℂ) • f x) z ∧
    HasDerivAt (laplace f) (laplace (fun x ↦ (x : ℂ) • f x) z) z := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hz
  let d := r / 4
  have hd : 0 < d := by unfold d; positivity
  let a := z - ↑(r / 2)
  let b := z + ↑(r / 2)
  have ha : LaplaceIntegrable f a := hball (by simp [a, abs_of_pos hr]; linarith)
  have hb : LaplaceIntegrable f b := hball (by simp [b, dist_eq_norm, abs_of_pos hr]; linarith)
  obtain ⟨w, hw, h⟩ := laplace_bound_strip ha hb
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun s (x : ℝ) ↦ exp (s * x) • (x : ℂ) • f x)
    (show {s : ℂ | s.re ∈ Ioo (z.re-d) (z.re+d)} ∈ 𝓝 z from
      continuous_re.continuousAt.preimage_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)))
    (hz.mono fun _ hs ↦ hs.integrable.aestronglyMeasurable) hz.self_of_nhds.integrable
    ?_ ?_ (hw.div_const d) ?_
  · have := ha.aestronglyMeasurable
    fun_prop
  · refine Eventually.of_forall fun x s ⟨hs, hs'⟩ ↦ ?_
    obtain ⟨u, hu, he⟩ : ∃ u : ℂ, u.re ∈ Icc a.re b.re ∧ u.re * x = s.re * x + |x| * d := by
      rcases le_total x 0 with hx|hx
      · refine ⟨s - d, ?_, ?_⟩
        · constructor <;> simp [a, b] <;> unfold d at * <;> linarith
        · rw [sub_re, ofReal_re, abs_of_nonpos hx]; ring
      · refine ⟨s + d, ?_, ?_⟩
        · constructor <;> simp [a, b] <;> unfold d at * <;> linarith
        · rw [add_re, ofReal_re, abs_of_nonneg hx]; ring
    rw [le_div_iff₀ hd]
    refine le_trans ?_ (h u hu x)
    simp only [norm_smul, norm_real, Real.norm_eq_abs, norm_exp, mul_re, ofReal_re, ofReal_im,
      mul_zero, sub_zero, he, Real.exp_add]
    rw [← mul_assoc, mul_right_comm, mul_assoc _ |x|]
    gcongr
    linarith [Real.add_one_le_exp (|x| * d)]
  · exact Eventually.of_forall fun x s _ ↦ by
      simpa [mul_smul] using
        ((hasDerivAt_id' s).mul_const (x : ℂ)).cexp.smul_const (f x)

lemma hasDerivAt_laplace (hz : ∀ᶠ s in 𝓝 z, LaplaceIntegrable f s) :
    HasDerivAt (laplace f) (laplace (fun x ↦ (x : ℂ) • f x) z) z :=
  (derivative_aux hz).2

lemma laplaceIntegrable_pow_smul (hz : ∀ᶠ s in 𝓝 z, LaplaceIntegrable f s) (n : ℕ) :
    LaplaceIntegrable (fun x ↦ (x : ℂ)^n • f x) z := by
  induction n generalizing z with
  | zero => simpa using hz.self_of_nhds
  | succ n ih =>
    simp only [pow_succ', mul_smul]
    exact (derivative_aux (hz.eventually_nhds.mono fun _ h ↦ ih h)).1

lemma iteratedDeriv_laplace (hz : ∀ᶠ s in 𝓝 z, LaplaceIntegrable f s) (n : ℕ) :
    iteratedDeriv n (laplace f) z = laplace (fun x ↦ (x : ℂ)^n • f x) z := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    simp only [pow_succ', mul_smul]
    refine ((hasDerivAt_laplace
      (hz.eventually_nhds.mono fun _ h ↦ laplaceIntegrable_pow_smul h n)).congr_of_eventuallyEq
      (hz.eventually_nhds.mono fun _ h ↦ ih h)).deriv

lemma analyticAt_laplace [CompleteSpace E] (hz : ∀ᶠ s in 𝓝 z, LaplaceIntegrable f s) :
    AnalyticAt ℂ (laplace f) z :=
  DifferentiableOn.analyticAt
    (fun _ hs ↦ (hasDerivAt_laplace hs).differentiableAt.differentiableWithinAt)
    hz.eventually_nhds

lemma laplaceIntegrable_of_compact (hf : Continuous f) (hc : HasCompactSupport f) (z : ℂ) :
    LaplaceIntegrable f z :=
  Continuous.integrable_of_hasCompactSupport (by fun_prop) (hc.smul_left)

lemma differentiable_laplace_of_compact (hf : Continuous f) (hc : HasCompactSupport f) :
    Differentiable ℂ (laplace f) :=
  fun _ ↦
    (hasDerivAt_laplace (Eventually.of_forall (laplaceIntegrable_of_compact hf hc))).differentiableAt

end OAI.Analysis.Langlands
