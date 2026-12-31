module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.MetricSpace.HausdorffAlexandroff

/-!
# Borel section for continuous maps on compact metrizable spaces

Use a Cantor parametrization and take the minimal preimage point.
-/

public section

namespace OAI.MeasureTheory.Langlands
open Set TopologicalSpace

variable {X Y : Type*}
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]


theorem measurable_section [Nonempty X] {f : X → Y} (hf : Continuous f) :
    ∃ s : Y → X, Measurable s ∧ ∀ x, f (s (f x)) = f x := by
  let := metrizableSpaceMetric X
  obtain ⟨a,ha,ha'⟩ := exists_nat_bool_continuous_surjective_of_compact X
  let e := cantorSetHomeomorphNatToBool
  have : CompactSpace cantorSet := e.symm.compactSpace
  let b := a ∘ e
  have hb : Continuous b := ha.comp e.continuous
  let g := f ∘ b
  have hg : Continuous g := hf.comp hb
  have ini (y : range f) : ∃ z : cantorSet, g z = y ∧
      ∀ w : cantorSet, g w = y → (z : ℝ) ≤ w := by
    have non : (g ⁻¹' {(y : Y)}).Nonempty := by
      obtain ⟨x,hx⟩ := y.property
      obtain ⟨z,rfl⟩ := (ha'.comp e.surjective) x
      exact ⟨z,hx⟩
    obtain ⟨z,hz,hm⟩ := (isClosed_singleton.preimage hg).isCompact.exists_isMinOn
      non continuous_subtype_val.continuousOn
    exact ⟨z,hz,fun _ hw ↦ hm hw⟩
  choose z hz hm using ini
  have mz : Measurable (fun y ↦ (z y : ℝ)) := by
    refine measurable_of_Iic fun r ↦ ?_
    have he : (fun y ↦ (z y : ℝ)) ⁻¹' Iic r =
        Subtype.val ⁻¹' (g '' (Subtype.val ⁻¹' Iic r)) :=
      Set.ext fun y ↦ ⟨fun h ↦ ⟨_,h,hz y⟩,
        fun ⟨w,hw,eq⟩ ↦ (hm y w eq).trans hw⟩
    rw [he]
    exact measurable_subtype_coe
      (((isClosed_Iic.preimage continuous_subtype_val).isCompact.image hg).isClosed.measurableSet)
  have mz' : Measurable z := mz.subtype_mk
  have me := MeasurableEmbedding.subtype_coe (isCompact_range hf).isClosed.measurableSet
  obtain ⟨s,ms,hs⟩ := me.exists_measurable_extend (hb.measurable.comp mz')
    (fun _ ↦ ‹Nonempty X›)
  refine ⟨s,ms,fun x ↦ ?_⟩
  let y : range f := ⟨f x,x,rfl⟩
  exact (congrArg f (congrFun hs y)).trans (hz y)

end OAI.MeasureTheory.Langlands
