module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Normed.Group.Quotient

/-! Subspace membership of a Bochner integral. -/

public section
namespace OAI.MeasureTheory.Langlands

open _root_.MeasureTheory

lemma integral_mem_submodule {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {μ : Measure X} {f : X → E}
    {S : Submodule ℝ E} (hS : IsClosed (S : Set E)) (h : ∀ᵐ x ∂μ, f x ∈ S) :
    ∫ x, f x ∂μ ∈ S := by
  by_cases hi : Integrable f μ
  · rw [← Submodule.Quotient.mk_eq_zero]
    change S.mkQL _ = 0
    rw [← S.mkQL.integral_comp_comm hi, ← integral_zero X (E ⧸ S)]
    exact integral_congr_ae (h.mono fun x hx => (Submodule.Quotient.mk_eq_zero _).mpr hx)
  · rw [integral_undef hi]
    exact zero_mem _

end OAI.MeasureTheory.Langlands
