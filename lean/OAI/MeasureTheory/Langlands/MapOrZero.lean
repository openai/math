module

public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.AEMeasurable

/-!
# Pushforward with zero default

In the Mathlib version used for the release, pushforward was zero for functions
that are not a.e. measurable. This convention matters for
claims made without measurability assumptions, such as the fields of `GoodContact`.
On a.e. measurable functions the two conventions agree.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace OAI.MeasureTheory.Langlands

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open scoped Classical in
/-- Pushforward with the release's convention for non-a.e.-measurable functions. -/
def mapOrZero (f : X → Y) (μ : Measure X) : Measure Y :=
  if AEMeasurable f μ then μ.map f else 0

variable {f : X → Y} {μ : Measure X}

lemma mapOrZero_eq_map (h : AEMeasurable f μ) : mapOrZero f μ = μ.map f :=
  ite_eq_left h

lemma mapOrZero_eq_zero (h : ¬ AEMeasurable f μ) : mapOrZero f μ = 0 :=
  ite_eq_right h

open scoped Classical in
/-- Agreement with the definition of `Measure.map` used in the release. -/
lemma mapOrZero_eq_mapₗ_or_zero :
    mapOrZero f μ = if h : AEMeasurable f μ then Measure.mapₗ (h.mk f) μ else 0 := by
  by_cases h : AEMeasurable f μ
  · rw [mapOrZero_eq_map h, Measure.map, dite_eq_left h, dite_eq_left h]
  · rw [mapOrZero_eq_zero h, dite_eq_right h]

lemma mapOrZero_smul {R : Type*} [SMul R ℝ≥0∞] [IsScalarTower R ℝ≥0∞ ℝ≥0∞] (c : R) :
    mapOrZero f (c • μ) = c • mapOrZero f μ := by
  suffices ∀ d : ℝ≥0∞, mapOrZero f (d • μ) = d • mapOrZero f μ by
    simpa using this (c • 1)
  clear c
  intro c
  rcases eq_or_ne c 0 with rfl | hc
  · simp [mapOrZero]
  have e : AEMeasurable f (c • μ) ↔ AEMeasurable f μ := by
    unfold AEMeasurable
    rw [Measure.ae_ennreal_smul_measure_eq hc]
  by_cases h : AEMeasurable f μ
  · rw [mapOrZero_eq_map (e.mpr h), mapOrZero_eq_map h, Measure.map_smul c h]
  · rw [mapOrZero_eq_zero (e.not.mpr h), mapOrZero_eq_zero h, smul_zero]

/-- Even for the zero measure, invariance with the old convention implies a.e. measurability. -/
theorem mapOrZero_eq_self_iff {g : X → X} :
    mapOrZero g μ = μ ↔ AEMeasurable g μ ∧ μ.map g = μ := by
  by_cases h : AEMeasurable g μ
  · rw [mapOrZero_eq_map h, and_iff_right h]
  · have hz : μ ≠ 0 := fun e ↦ h (e.symm ▸ aemeasurable_zero_measure)
    rw [mapOrZero_eq_zero h]
    exact iff_of_false hz.symm (fun e ↦ h e.1)

instance [IsFiniteMeasure μ] : IsFiniteMeasure (mapOrZero f μ) := by
  rw [mapOrZero]
  split_ifs <;> infer_instance

end OAI.MeasureTheory.Langlands
