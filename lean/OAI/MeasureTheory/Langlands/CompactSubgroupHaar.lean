module

public import OAI.MeasureTheory.Langlands.HaarProb

/-!
# Haar probability of a compact subgroup
-/

public noncomputable section
set_option autoImplicit false

namespace OAI.MeasureTheory.Langlands

open _root_.MeasureTheory Topology Set
open scoped Pointwise ENNReal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

/-- Haar probability of a compact subgroup, as a measure on the ambient group;
zero if not compact. -/
def subHaar (S : Subgroup G) : Measure G := by
  classical
  exact if _h : CompactSpace S then (haarProb S).map Subtype.val else 0

variable {S : Subgroup G}

lemma subHaar_eq (S : Subgroup G) [CompactSpace S] :
    subHaar S = (haarProb S).map Subtype.val := by
  rw [subHaar, dite_eq_left (inferInstance : CompactSpace S)]

instance subHaar_prob (S : Subgroup G) [CompactSpace S] :
    IsProbabilityMeasure (subHaar S) := by
  rw [subHaar_eq]
  exact (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr inferInstance

instance subHaar_finite (S : Subgroup G) : IsFiniteMeasure (subHaar S) := by
  by_cases h : CompactSpace S
  · infer_instance
  · rw [subHaar, dite_eq_right h]
    infer_instance

lemma prob_subHaar (hS : IsCompact (S : Set G)) :
    IsProbabilityMeasure (subHaar S) :=
  letI := isCompact_iff_compactSpace.mp hS
  inferInstance

lemma ae_subHaar [T2Space G] (S : Subgroup G) : ∀ᵐ x ∂subHaar S, x ∈ S := by
  by_cases h : CompactSpace S
  · rw [subHaar_eq]
    have hS : IsCompact (S : Set G) := isCompact_iff_compactSpace.mpr h
    exact (ae_map_iff measurable_subtype_coe.aemeasurable hS.measurableSet).mpr
      (Filter.Eventually.of_forall fun x => x.property)
  · rw [subHaar, dite_eq_right h]
    simp

lemma map_mul_subHaar {x : G} (hx : x ∈ S) :
    (subHaar S).map (x * ·) = subHaar S := by
  by_cases h : CompactSpace S
  · rw [subHaar_eq, Measure.map_map (measurable_const_mul _) measurable_subtype_coe]
    let y : S := ⟨x,hx⟩
    change Measure.map (Subtype.val ∘ (y * ·)) _ = _
    rw [← Measure.map_map measurable_subtype_coe (measurable_const_mul _),
        map_mul_left_eq_self]
  · rw [subHaar, dite_eq_right h, Measure.map_zero]

lemma map_mul_right_subHaar {x : G} (hx : x ∈ S) :
    (subHaar S).map (· * x) = subHaar S := by
  by_cases h : CompactSpace S
  · rw [subHaar_eq, Measure.map_map (measurable_mul_const _) measurable_subtype_coe]
    let y : S := ⟨x,hx⟩
    change Measure.map (Subtype.val ∘ (· * y)) _ = _
    rw [← Measure.map_map measurable_subtype_coe (measurable_mul_const _),
        map_mul_right_eq_self]
  · rw [subHaar, dite_eq_right h, Measure.map_zero]

lemma map_subHaar
    {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] (f : G →ₜ* H) (hS : IsCompact (S : Set G)) :
    (subHaar S).map f = subHaar (S.map f.toMonoidHom) := by
  have := isCompact_iff_compactSpace.mp hS
  let T := S.map f.toMonoidHom
  have : CompactSpace T :=
    isCompact_iff_compactSpace.mp (hS.image (map_continuous f))
  let g : S →ₜ* T :=
    ⟨(f.toMonoidHom.comp S.subtype).codRestrict T (fun x => ⟨x, x.2, rfl⟩),
     ((map_continuous f).comp continuous_subtype_val).subtype_mk _⟩
  have hs : Function.Surjective g := by
    rintro ⟨_,x,hx,rfl⟩
    exact ⟨⟨x,hx⟩, rfl⟩
  change _ = subHaar T
  rw [subHaar_eq, subHaar_eq, Measure.map_map (map_continuous f).measurable measurable_subtype_coe,
    ← (haarProb_preserving g hs).map_eq,
    Measure.map_map measurable_subtype_coe (map_continuous g).measurable]
  rfl

end OAI.MeasureTheory.Langlands
