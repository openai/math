module

public import Mathlib.MeasureTheory.Measure.FiniteMeasure

/-!
# Weak convergence with scaling

Packaging convergence of measures with rescaled mass. Test integral statements refer
directly to the original measures.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology

namespace OAI.MeasureTheory.Langlands

variable {I X : Type*} [MeasurableSpace X] [TopologicalSpace X]
  [OpensMeasurableSpace X]

omit [TopologicalSpace X] [OpensMeasurableSpace X] in
/-- Regard a finite measure as bundled. -/
def bundledFinite (μ : Measure X) [IsFiniteMeasure μ] : FiniteMeasure X :=
  ⟨μ, inferInstance⟩

/-- Weak convergence with a scaling, nonnegative along the filter. -/
structure WeakScaled (l : Filter I) (c : I → ℝ) (μ : I → Measure X) (ν : Measure X)
    [∀ i, IsFiniteMeasure (μ i)] [IsFiniteMeasure ν] : Prop where
  nonneg : ∀ᶠ i in l, 0 ≤ c i
  tendsto : Tendsto
    (fun i => (c i).toNNReal • bundledFinite (μ i))
    l (𝓝 (bundledFinite ν))

namespace WeakScaled

variable {l : Filter I} {c : I → ℝ} {μ : I → Measure X} {ν : Measure X}
  [∀ i, IsFiniteMeasure (μ i)] [IsFiniteMeasure ν]

lemma mapped {Y : Type*} [MeasurableSpace Y] [TopologicalSpace Y] [BorelSpace Y]
    (h : WeakScaled l c μ ν) {f : X → Y} (hf : Continuous f)
    {μ' : I → Measure Y} {ν' : Measure Y}
    [∀ i, IsFiniteMeasure (μ' i)] [IsFiniteMeasure ν']
    (hi : ∀ i, μ' i = (μ i).map f) (hn : ν' = ν.map f) :
    WeakScaled l c μ' ν' := by
  have hi' : μ' = fun i => (μ i).map f := funext hi
  subst μ' ν'
  have hm := FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ h.tendsto hf
  refine ⟨h.nonneg, hm.congr (fun i => ?_)⟩
  exact Subtype.ext (Measure.map_smul _ hf.measurable.aemeasurable)

end WeakScaled
end OAI.MeasureTheory.Langlands
