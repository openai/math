module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeSample
public import OAI.NumberTheory.Langlands.IsSparse.SparseDefs
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermSparse

/-! Sample associated to prime motions. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

namespace PrimeMotion

open MeasureTheory.Langlands

variable {R : Arith} {P : PrimePlaces R} {G : Type} (m : PrimeMotion P G)

lemma selected_of_sparse (h : IsSparse m.retainedᶜ) (γ : ReturnGerm P) : γ.Selected m.sample := by
  simpa only [Set.mem_compl_iff, not_not, selected_sample] using γ.avoid_sparse h

variable [MeasurableSpace G]

lemma sample_isMeasurable (hm : ∀ p, Measurable (m.h p)) : m.sample.IsMeasurable := by
  refine ⟨hm, fun p => ?_⟩
  by_cases hp : p ∈ m.retained <;> simp [sample, hp]

lemma sample_law : m.sample.law 1 = m.measure := by
  funext p
  by_cases hp : p ∈ m.retained <;> simp [Sample.law, sample, hp, measure, law]
  · rfl
  · rw [mapOrZero_eq_map aemeasurable_zero_measure, Measure.map_zero]

variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

lemma Horizon.isHorizon {m : PrimeMotion P G} (h : m.Horizon) (hm : ∀ p, Measurable (m.h p)) :
    m.sample.IsHorizon 1 where
  toIsMeasurable := m.sample_isMeasurable hm
  pos := zero_lt_one
  horizon := by rw [sample_law]; exact h

end PrimeMotion

end OAI.NumberTheory.Langlands.ArithmeticIntersections
