module

public import OAI.MeasureTheory.Langlands.MapOrZero
public import Mathlib.Probability.HasLaw

/-!
# Laws with the release's pushforward convention

A pushforward equal to a probability measure could not have been zero. Thus
the release's hypothesis already included the a.e. measurability required by
Mathlib's `HasLaw`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace OAI.MeasureTheory.Langlands

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {f : X → Y}

theorem mapOrZero_eq_iff_hasLaw [IsProbabilityMeasure ν] :
    mapOrZero f μ = ν ↔ HasLaw f ν μ := by
  constructor
  · intro h
    have hm : AEMeasurable f μ := by
      by_contra e
      exact IsProbabilityMeasure.ne_zero ν (h.symm.trans (mapOrZero_eq_zero e))
    exact ⟨hm, (mapOrZero_eq_map hm).symm.trans h⟩
  · exact fun h ↦ (mapOrZero_eq_map h.aemeasurable).trans h.map_eq

/-- Almost-everywhere statements along the release's pushforward need only
be proved in the a.e. measurable case. -/
lemma ae_mapOrZero_iff {p : Y → Prop} :
    (∀ᵐ y ∂mapOrZero f μ, p y) ↔ AEMeasurable f μ → ∀ᵐ y ∂μ.map f, p y := by
  by_cases h : AEMeasurable f μ
  · rw [mapOrZero_eq_map h, imp_iff_right h]
  · simp [h, mapOrZero_eq_zero h]

end OAI.MeasureTheory.Langlands
