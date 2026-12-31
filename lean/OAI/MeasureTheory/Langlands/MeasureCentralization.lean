module

public import OAI.MeasureTheory.Langlands.ProductOrZero
public import OAI.MeasureTheory.Langlands.HaarProb
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Centralization of a measure
-/

@[expose] public section
noncomputable section

open MeasureTheory Function Filter
open scoped ComplexConjugate

namespace OAI.MeasureTheory.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G)

/-- Average a measure over conjugation. -/
def centralize : Measure G :=
  mapOrZero (fun p ↦ p.1 * p.2 * p.1⁻¹) (prodOrZero (haarProb G) μ)

instance [IsFiniteMeasure μ] : IsFiniteMeasure (centralize μ) := by
  rw [centralize, prodOrZero_eq_prod]
  infer_instance

variable [SecondCountableTopology G]

lemma centralize_preserving :
    MeasurePreserving (fun p => p.1 * p.2 * p.1⁻¹) (prodOrZero (haarProb G) μ) (centralize μ) :=
  ⟨by fun_prop, (mapOrZero_eq_map (by fun_prop)).symm⟩

lemma centralize_eq_map [SFinite μ] :
    centralize μ = ((haarProb G).prod μ).map (fun p ↦ p.1 * p.2 * p.1⁻¹) := by
  rw [centralize, prodOrZero_eq_prod, mapOrZero_eq_map (by fun_prop)]

lemma centralize_preserving_of_sFinite [SFinite μ] :
    MeasurePreserving (fun p ↦ p.1 * p.2 * p.1⁻¹) ((haarProb G).prod μ) (centralize μ) :=
  ⟨by fun_prop, (centralize_eq_map μ).symm⟩

instance [IsProbabilityMeasure μ] : IsProbabilityMeasure (centralize μ) := by
  rw [centralize_eq_map]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

lemma map_conj_centralize [SFinite μ] (k : G) :
    (centralize μ).map (fun x => k * x * k⁻¹) = centralize μ := by
  let s := fun p : G × G => p.1 * p.2 * p.1⁻¹
  let h := centralize_preserving_of_sFinite μ
  have g := h.comp ((measurePreserving_mul_left (haarProb G) k).prod (MeasurePreserving.id μ))
  rw [← h.map_eq, Measure.map_map (by fun_prop) h.measurable]
  have eq : (fun x => k * x * k⁻¹) ∘ s = s ∘ Prod.map (k * ·) id := by
    ext; simp [s, mul_assoc]
  rw [eq, g.map_eq, h.map_eq]

lemma map_centralize [SFinite μ] {f : G → G} (hf : Measurable f)
    (he : ∀ k x, f (k * x * k⁻¹) = k * f x * k⁻¹) :
    (centralize μ).map f = centralize (μ.map f) := by
  let s := fun p : G × G => p.1 * p.2 * p.1⁻¹
  have g := (centralize_preserving_of_sFinite (μ.map f)).comp
    ((MeasurePreserving.id _).prod (show MeasurePreserving f μ (μ.map f) from ⟨hf, rfl⟩))
  rw [centralize_eq_map, Measure.map_map hf (centralize_preserving μ).measurable,
    show f ∘ s = s ∘ Prod.map id f by ext; exact he _ _]
  exact g.map_eq

variable {μ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : G → E}

omit [NormedSpace ℝ E] in
lemma integrable_prod_centralize (hf : Integrable f (centralize μ)) :
    Integrable (fun p => f (p.1 * p.2 * p.1⁻¹)) (prodOrZero (haarProb G) μ) :=
  ((centralize_preserving μ).integrable_comp hf.aestronglyMeasurable).mpr hf

lemma integral_centralize [SFinite μ] (hf : Integrable f (centralize μ)) :
    ∫ x, f x ∂centralize μ =
      ∫ k, ∫ x, f (k * x * k⁻¹) ∂μ ∂haarProb G := by
  have hi := integrable_prod_centralize hf
  rw [prodOrZero_eq_prod] at hi
  rw [centralize_eq_map] at hf ⊢
  exact (integral_map (by fun_prop) hf.aestronglyMeasurable).trans (integral_prod _ hi)

end OAI.MeasureTheory.Langlands
