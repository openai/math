module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv

/-!
# Convergence of integrals
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open Set Filter MeasureTheory
set_option autoImplicit false

section
variable {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure α} [IsFiniteMeasure μ] {S : Set α} {f : ℋ (α → F)}

/-- Integral converges to zero by uniform convergence on a fixed set of full measure. -/
theorem cv_integral_finite_zero (hμ : ∀ᵐ p ∂μ, p ∈ S)
    (hc : ∀ p : ℋ α, Ev (p ∈ S) → Cv (f p) 0) :
    Cv (∫ p, f p ∂μ) 0 := by
  refine NormedAddGroup.tendsto_nhds_zero.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hmul⟩ := exists_pos_mul_lt hε (μ.real univ)
  have h : Ev (∀ p ∈ S, ‖f p‖ ≤ δ) :=
    Ev.forall_iff.mpr fun p => Ev.imp_iff.mpr fun hp =>
      (tendsto_zero_iff_norm_tendsto_zero.mp (hc p hp)).eventually (ge_mem_nhds hδ)
  rw [mul_comm] at hmul
  exact h.mono fun h => (norm_integral_le_of_norm_le_const (hμ.mono h)).trans_lt hmul

/-- Integral convergence by uniform convergence, on a fixed set of full measure. -/
theorem cv_integral_finite_of_close {f₀ : α → F}
    (hμ : ∀ᵐ p ∂μ, p ∈ S) (hf : Ev (Integrable f μ)) (h₀ : Integrable f₀ μ)
    (hc : ∀ p : ℋ α, Ev (p ∈ S) → Cv (f p - f₀ p) 0) :
    Cv (∫ p, f p ∂μ) (∫ p, f₀ p ∂μ) := by
  apply tendsto_sub_nhds_zero_iff.mp
  have c := cv_integral_finite_zero (f := fun p => f p - f₀ p) hμ hc
  exact c.congr_ev (hf.mono fun h => integral_sub h h₀)

end

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [MeasureSpace E] [BorelSpace E] [IsLocallyFiniteMeasure (volume : Measure E)]
  {D : Set E} {k : ℕ∞}

/-- Given converging jets, integration with a fixed compact support.
Only order zero needed. -/
theorem cv_integral_of_cvJet {f : ℋ (E → ℝ)} {f₀ : E → ℝ}
    (hc : IsCompact D)
    (hf : ∀ y : ℋ E, Ev (y ∈ D) → ∀ z ∈ D, Cv y z → CvJet k f y f₀ z)
    (hs : Ev (∀ y ∉ D, f y = 0)) (hs₀ : ∀ y ∉ D, f₀ y = 0) :
    Cv (∫ y, f y) (∫ y, f₀ y) := by
  have h₀ y (hy : y ∈ D) := (hf y (Ev.all hy) y hy cv_const).reg.continuousAt
  suffices c : Cv (∫ y in D, f y) (∫ y in D, f₀ y) by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs₀]
    exact c.congr_ev (hs.mono fun h => setIntegral_eq_integral_of_forall_compl_eq_zero h)
  have : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hc.measure_lt_top.ne
  apply cv_integral_finite_of_close (ae_restrict_mem hc.measurableSet)
  · have h : Ev (ContinuousOn f D) := by
      refine Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy => ?_
      obtain ⟨a, ha, c⟩ := exists_cv_mem hc hy
      exact ((hf y hy a ha c).uc 0 (by simp)).mono fun h =>
        h.continuousAt.continuousWithinAt
    exact h.mono fun h => h.integrableOn_compact hc
  · exact ContinuousOn.integrableOn_compact hc fun y hy => (h₀ y hy).continuousWithinAt
  · intro y hy
    obtain ⟨a, ha, c⟩ := exists_cv_mem hc hy
    simpa only [sub_self] using (hf y hy a ha c).val.sub (c.post (h₀ a ha))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
