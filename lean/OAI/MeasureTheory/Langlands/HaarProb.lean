module

public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-! Haar probability on a compact group. Unlike `Measure.haar`, this is normalized.
We use a measure rather than a `ProbabilityMeasure` for the instances. -/

public section
noncomputable section

namespace OAI.MeasureTheory.Langlands
open _root_.MeasureTheory MeasureTheory.Measure Set

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Haar probability. -/
def haarProb : Measure G :=
  haarMeasure ⟨⟨univ, isCompact_univ⟩, by simp⟩

instance : IsHaarMeasure (haarProb G) := by unfold haarProb; infer_instance

instance : IsProbabilityMeasure (haarProb G) :=
  ⟨haarMeasure_self (K₀ := (⟨⟨univ, isCompact_univ⟩, by simp⟩))⟩

variable {G}

/-- Uniqueness among left-invariant probabilities (no regularity assumption needed). -/
theorem eq_haarProb (μ : Measure G) [IsMulLeftInvariant μ] [IsProbabilityMeasure μ] :
    μ = haarProb G := by
  have : IsHaarMeasure μ :=
    isHaarMeasure_of_isCompact_nonempty_interior μ univ isCompact_univ (by simp)
      (by simp) (measure_ne_top _ _)
  exact isHaarMeasure_eq_of_isProbabilityMeasure μ _

instance : IsMulRightInvariant (haarProb G) where
  map_mul_right_eq_self g := by
    have : IsProbabilityMeasure ((haarProb G).map (· * g)) :=
      (isProbabilityMeasure_map_iff (measurable_mul_const g).aemeasurable).mpr inferInstance
    exact eq_haarProb _

instance : IsInvInvariant (haarProb G) := by
  have : IsProbabilityMeasure (haarProb G).inv :=
    (isProbabilityMeasure_map_iff measurable_inv.aemeasurable).mpr inferInstance
  exact ⟨eq_haarProb (haarProb G).inv⟩

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [MeasurableSpace H] [BorelSpace H]

theorem haarProb_prod [BorelSpace (G × H)] :
    haarProb (G × H) = (haarProb G).prod (haarProb H) :=
  (eq_haarProb _).symm

theorem haarProb_preserving (f : G →ₜ* H) (hf : Function.Surjective f) :
    MeasurePreserving f (haarProb G) (haarProb H) :=
  MonoidHom.measurePreserving (f := f.toMonoidHom) f.continuous hf (by simp)

end OAI.MeasureTheory.Langlands
