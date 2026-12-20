module
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Support of a Radon law on compactum
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open MeasureTheory Topology
open scoped Classical

universe u

variable {X : Type u} [TopologicalSpace X]
  [MeasurableSpace X] [BorelSpace X]

variable (μ : Measure X) [μ.Regular]

omit [BorelSpace X] in
lemma support_ae : μ.support ∈ ae μ := by
  change μ μ.supportᶜ = 0
  by_contra bad
  obtain ⟨K, hs, hK, hpos⟩ :=
    Measure.isOpen_compl_support.exists_lt_isCompact (pos_iff_ne_zero.mpr bad)
  rw [Measure.compl_support_eq_sUnion, Set.sUnion_eq_biUnion] at hs
  obtain ⟨u, hu, hf, h⟩ := hK.elim_finite_subcover_image (fun _ h => h.1) hs
  apply hpos.ne'
  exact measure_mono_null h ((measure_biUnion_null_iff hf.countable).mpr fun _ hv => (hu hv).2)

/-- Measure restricted to the subtype support. -/
def onSupport : Measure μ.support := μ.comap Subtype.val

lemma map_onSupport : (onSupport μ).map Subtype.val = μ := by
  rw [onSupport, map_comap_subtype_coe Measure.isClosed_support.measurableSet]
  exact Measure.restrict_eq_self_of_ae_mem (support_ae μ)

instance [IsProbabilityMeasure μ] : IsProbabilityMeasure (onSupport μ) where
  measure_univ := by
    have : (onSupport μ).map Subtype.val Set.univ = 1 := by
      rw [map_onSupport, measure_univ]
    rwa [Measure.map_apply continuous_subtype_val.measurable MeasurableSet.univ] at this

instance [T2Space X] [IsProbabilityMeasure μ] : (onSupport μ).Regular := by
  have e := (Measure.isClosed_support (μ := μ)).isClosedEmbedding_subtypeVal
  have ir : (onSupport μ).InnerRegular := ⟨Measure.InnerRegularWRT.comap
    Measure.InnerRegular.innerRegular e.measurableEmbedding
    (fun _ h => e.measurableEmbedding.measurableSet_image' h)
    (fun _ _ h => e.isCompact_preimage h)⟩
  infer_instance

end OAI.NumberTheory.HeckeWeil.T
