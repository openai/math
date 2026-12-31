module

public import OAI.MeasureTheory.Langlands.IntegralEquiv

/-!
# Unfolding sums
-/

public section

namespace OAI.MeasureTheory.Langlands

open _root_.MeasureTheory MeasureTheory.Measure Topology TopologicalSpace
open scoped ENNReal NNReal

variable {X Y I E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y}

/-- Integral equivalence to a countable family over Y. This packages absolute convergence
and equality in sum-unfolding arguments. -/
structure SumIntegralEquiv [TopologicalSpace E] [SMul ℝ≥0 E]
    (μ : Measure X) (f : X → E) (ν : Measure Y) (g : Y → I → E) : Prop where
  countable : Countable I
  equiv : ∀ [MeasurableSpace I] [DiscreteMeasurableSpace I],
    IntegralEquiv μ f (ν.prod count) (fun p ↦ g p.1 p.2)

namespace SumIntegralEquiv

theorem lintegral_eq {f : X → ℝ≥0∞} {g : Y → I → ℝ≥0∞}
    (h : SumIntegralEquiv μ f ν g) :
    ∫⁻ x, f x ∂μ = ∫⁻ y, ∑' i, g y i ∂ν := by
  have := h.countable
  let : MeasurableSpace I := ⊤
  rw [h.equiv.lintegral_eq, lintegral_prod _ h.equiv.right.aemeasurable]
  simp_rw [lintegral_count]

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E} {g : Y → I → E}

theorem lintegral_enorm (h : SumIntegralEquiv μ f ν g) :
    ∫⁻ x, ‖f x‖ₑ ∂μ = ∫⁻ y, ∑' i, ‖g y i‖ₑ ∂ν := by
  have := h.countable
  let : MeasurableSpace I := ⊤
  rw [h.equiv.lintegral_enorm, lintegral_prod _ h.equiv.right.enorm]
  simp_rw [lintegral_count]

theorem integrable_iff (h : SumIntegralEquiv μ f ν g) :
    Integrable f μ ↔ (∫⁻ y, ∑' i, ‖g y i‖ₑ ∂ν) < ⊤ := by
  let : MeasurableSpace I := ⊤
  rw [← h.lintegral_enorm]
  exact ⟨fun hf ↦ hf.2, fun hf ↦ ⟨h.equiv.left, hf⟩⟩

variable [SFinite ν]

theorem ae_summable_norm (h : SumIntegralEquiv μ f ν g) (hf : Integrable f μ) :
    ∀ᵐ y ∂ν, Summable fun i ↦ ‖g y i‖ := by
  have := h.countable
  let : MeasurableSpace I := ⊤
  exact (h.equiv.integrable_iff.mp hf).prod_right_ae.mono fun _ ↦ integrable_count_iff.mp

variable [CompleteSpace E]

private theorem both (h : SumIntegralEquiv μ f ν g) (hf : Integrable f μ) :
    Integrable (fun y ↦ ∑' i, g y i) ν ∧
    ∫ x, f x ∂μ = ∫ y, ∑' i, g y i ∂ν := by
  have := h.countable
  let : MeasurableSpace I := ⊤
  have hg := h.equiv.integrable_iff.mp hf
  have eq : (fun y ↦ ∫ i, g y i ∂count) =ᵐ[ν] fun y ↦ ∑' i, g y i := by
    filter_upwards [hg.prod_right_ae] with y hy
    simpa [measureReal_def] using integral_countable hy
  rw [h.equiv.integral_eq, integral_prod _ hg]
  exact ⟨hg.integral_prod_left.congr eq, integral_congr_ae eq⟩

theorem integrable_tsum (h : SumIntegralEquiv μ f ν g) (hf : Integrable f μ) :
    Integrable (fun y ↦ ∑' i, g y i) ν := (h.both hf).1

theorem integral_eq (h : SumIntegralEquiv μ f ν g) (hf : Integrable f μ) :
    ∫ x, f x ∂μ = ∫ y, ∑' i, g y i ∂ν := (h.both hf).2

end SumIntegralEquiv

end OAI.MeasureTheory.Langlands
