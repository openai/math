module

public import OAI.MeasureTheory.Langlands.MapOrZero
public import Mathlib.MeasureTheory.Group.Measure

/-! # Left invariance for arbitrary σ-algebras -/

@[expose] public section

open MeasureTheory

namespace OAI.MeasureTheory.Langlands

section LeftTranslation

/-- Additive left translations are a.e. measurable with respect to `μ`. -/
class AEMeasurableAddLeftTranslations {G : Type*} [MeasurableSpace G] [Add G]
    (μ : Measure G) : Prop where
  aemeasurable (g : G) : AEMeasurable (g + ·) μ

variable {G : Type*} [MeasurableSpace G] [Mul G]

/-- Left translations are a.e. measurable with respect to `μ`. -/
@[to_additive existing AEMeasurableAddLeftTranslations]
class AEMeasurableLeftTranslations (μ : Measure G) : Prop where
  aemeasurable (g : G) : AEMeasurable (g * ·) μ

@[to_additive aemeasurableAddLeftTranslations_of_measurable]
instance aemeasurableLeftTranslations_of_measurable (μ : Measure G) [MeasurableConstSMul G G] : AEMeasurableLeftTranslations μ :=
  ⟨fun g ↦ (measurable_const_smul g).aemeasurable⟩

/-- Left invariance in the release included a.e. measurability of translations.
This matters when the σ-algebra is not assumed to be the Borel σ-algebra. -/
@[to_additive add_invariant_mapOrZero_iff]
lemma invariant_mapOrZero_iff (μ : Measure G) :
    (∀ g : G, mapOrZero (g * ·) μ = μ) ↔
      μ.IsMulLeftInvariant ∧ AEMeasurableLeftTranslations μ := by
  constructor
  · intro h
    have hm (g : G) : AEMeasurable (g * ·) μ := by
      exact (mapOrZero_eq_self_iff.mp (h g)).1
    exact ⟨⟨fun g ↦ (mapOrZero_eq_map (hm g)).symm.trans (h g)⟩, ⟨hm⟩⟩
  · rintro ⟨hi, hm⟩ g
    exact (mapOrZero_eq_map (hm.aemeasurable g)).trans (hi.map_mul_left_eq_self g)

@[to_additive]
lemma AEMeasurableLeftTranslations.invariant (μ : Measure G)
    [hm : AEMeasurableLeftTranslations μ] [hi : μ.IsMulLeftInvariant] :
    SMulInvariantMeasure G G μ :=
  ⟨fun g _ hs ↦ Measure.measure_preimage_of_map_eq_self (hi.map_mul_left_eq_self g)
    (hm.aemeasurable g) hs.nullMeasurableSet⟩

end LeftTranslation

section Haar

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]

/-- Additive Haar measure as defined in the release, on an arbitrary σ-algebra. -/
class IsAddHaarMeasureForMapOrZero {G : Type*} [AddGroup G] [TopologicalSpace G]
    [MeasurableSpace G] (μ : Measure G) : Prop where
  translations : AEMeasurableAddLeftTranslations μ
  haar : μ.IsAddHaarMeasure

/-- Haar measure as defined in the release, on an arbitrary σ-algebra. -/
@[to_additive existing]
class IsHaarMeasureForMapOrZero (μ : Measure G) : Prop where
  translations : AEMeasurableLeftTranslations μ
  haar : μ.IsHaarMeasure

@[to_additive]
instance isHaarMeasureForMapOrZero_of_ae (μ : Measure G)
    [AEMeasurableLeftTranslations μ] [μ.IsHaarMeasure] :
    IsHaarMeasureForMapOrZero μ :=
  ⟨inferInstance, inferInstance⟩

/-- The three requirements in the original Haar measure class. -/
@[to_additive]
theorem isHaarMeasureForMapOrZero_iff (μ : Measure G) :
    IsHaarMeasureForMapOrZero μ ↔ IsFiniteMeasureOnCompacts μ ∧
      (∀ g : G, mapOrZero (g * ·) μ = μ) ∧ μ.IsOpenPosMeasure := by
  rw [invariant_mapOrZero_iff]
  constructor
  · rintro ⟨hm, haar⟩
    exact ⟨haar.toIsFiniteMeasureOnCompacts, ⟨haar.toIsMulLeftInvariant, hm⟩,
      haar.toIsOpenPosMeasure⟩
  · rintro ⟨hc, ⟨hi, hm⟩, hp⟩
    exact ⟨hm,
           { toIsFiniteMeasureOnCompacts := hc
             toIsMulLeftInvariant := hi
             toIsOpenPosMeasure := hp }⟩

/-- Under a.e. measurability of translations, the two Haar measure classes agree. -/
@[to_additive]
theorem isHaarMeasureForMapOrZero_iff_of_ae {μ : Measure G}
    [hm : AEMeasurableLeftTranslations μ] :
    IsHaarMeasureForMapOrZero μ ↔ μ.IsHaarMeasure :=
  ⟨fun h ↦ h.haar, fun h ↦ ⟨hm, h⟩⟩

end Haar

end OAI.MeasureTheory.Langlands
