module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Measures described as finite sums of weighted masses
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open MeasureTheory

variable {ι : Type*} [Fintype ι] {α : Type*} [MeasurableSpace α]

structure Atoms (μ : Measure α) (w : ι → ℝ) (x : ι → α) : Prop where
  nonneg (i) : 0 ≤ w i
  eqn : μ = ∑ i, ENNReal.ofReal (w i) • Measure.dirac (x i)

namespace Atoms
variable [MeasurableSingletonClass α] {μ : Measure α} {w : ι → ℝ} {x : ι → α}
variable {E : Type*} [NormedAddCommGroup E]

theorem ae (h : Atoms μ w x) {p : α → Prop} (hp : ∀ i, p (x i)) : ∀ᵐ a ∂μ, p a := by
  rw [h.eqn, ae_finsetSum_measure_iff]
  intro i _
  simp [ae_iff, hp]

theorem integrable (h : Atoms μ w x) (f : α → E) : Integrable f μ := by
  rw [h.eqn, integrable_finsetSum_measure]
  exact fun i _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem integral [NormedSpace ℝ E] [CompleteSpace E] (h : Atoms μ w x) (f : α → E) :
    ∫ a, f a ∂μ = ∑ i, w i • f (x i) := by
  have hi := h.integrable f
  rw [h.eqn] at *
  rw [integral_finsetSum_measure (integrable_finsetSum_measure.mp hi)]
  simp [integral_smul_measure, h.nonneg]

end Atoms
end OAI.NumberTheory.BSD.RADCOM
