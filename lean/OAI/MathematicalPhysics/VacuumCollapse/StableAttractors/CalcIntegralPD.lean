module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Integrating a partial derivative

Adding a divergence to an integrand, using ordinary Bochner integrals.
The rest of the integrand need not be proved integrable.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section

open MeasureTheory
open scoped Accelerate FastAdditive

variable {E F ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {a : E → F}

lemma integral_pd_zero {i : ι} (hr : Differentiable ℝ a)
    (h : Integrable a μ) (h' : Integrable (pd i a) μ) :
    ∫ x, pd i a x ∂μ = 0 := by
  simpa [pd] using integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (μ := μ) (f := fun _ => (1:ℝ)) (g := a) (v := axis E i) (by simp)
    (by simp only [one_smul]; exact h') (by simp only [one_smul]; exact h)
    (fun _ _ => differentiableAt_const _) (fun x _ => hr x)

omit [FiniteDimensional ℝ E] in
lemma integrable_pd_of_compact (cp : HasCompactSupport a)
    (ca : ∀ x, CAt 1 a x) (i : ι) : Integrable (pd i a) μ :=
  (continuous_iff_continuousAt.mpr fun x =>
    ((ca x).pd i (l := 0) le_rfl).continuousAt).integrable_of_hasCompactSupport
      (cp.fderiv_apply ℝ _)

lemma integral_pd_zero_of_compact (cp : HasCompactSupport a)
    (ca : ∀ x, CAt 1 a x) (i : ι) :
    ∫ x, pd i a x ∂μ = 0 :=
  integral_pd_zero (fun x => (ca x).diff1)
    ((continuous_iff_continuousAt.mpr fun x => (ca x).continuousAt).integrable_of_hasCompactSupport cp)
    (integrable_pd_of_compact cp ca i)

lemma integral_add_pd (cp : HasCompactSupport a)
    (ca : ∀ x, CAt 1 a x) (i : ι) (f : E → F) :
    (∫ x, f x + pd i a x ∂μ) = ∫ x, f x ∂μ := by
  have hi : Integrable (pd i a) μ := integrable_pd_of_compact cp ca i
  by_cases hf : Integrable f μ
  · rw [integral_add hf hi, integral_pd_zero_of_compact cp ca, add_zero]
  · rw [integral_undef _, integral_undef hf]
    intro h
    change Integrable (f + pd i a) μ at h
    exact hf (by simpa using h.sub hi)

lemma integral_add_sum_pd [Fintype ι] {a : ι → E → F}
    (cp : ∀ i, HasCompactSupport (a i)) (ca : ∀ i x, CAt 1 (a i) x) (f : E → F) :
    (∫ x, f x + ∑ i, pd i (a i) x ∂μ) = ∫ x, f x ∂μ := by
  classical
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have e (x : E) : f x + ∑ j ∈ insert i s, pd j (a j) x =
        (f x + ∑ j ∈ s, pd j (a j) x) + pd i (a i) x := by
      rw [Finset.sum_insert hi, add_assoc, add_comm (pd i (a i) x)]
    simp_rw [e]
    exact (integral_add_pd (cp i) (ca i) i _).trans ih

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
