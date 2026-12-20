module

public import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Portmanteau criterion for arbitrary filters and finite measures

For each bounded continuous test function, push the measures into
a compact interval. Every ultrafilter limit there agrees with the
target: use open bounds for target, closed bounds for limit.
-/

public section
open MeasureTheory Set Filter TopologicalSpace
open scoped Topology ENNReal NNReal

namespace OAI.NumberTheory.BSD
variable {ι α : Type*} [TopologicalSpace α] [MeasurableSpace α]
variable {f : ι → FiniteMeasure α} {l : Filter ι} {μ : FiniteMeasure α}

private lemma port_compact [MetrizableSpace α] [CompactSpace α] [BorelSpace α]
    (ht : Tendsto (fun i => (f i).mass) l (𝓝 μ.mass))
    (h : ∀ s, IsOpen s → μ.toMeasure s ≤ liminf (fun i => (f i).toMeasure s) l) :
    Tendsto f l (𝓝 μ) := by
  rw [tendsto_iff_ultrafilter]
  intro U hU
  obtain ⟨c,hc⟩ := exists_gt μ.mass
  obtain ⟨ν, -, hν⟩ := isCompact_iff_ultrafilter_le_nhds.mp
    (isCompact_setOfPred_finiteMeasure_le_of_compactSpace α c)
    (U.map f) (le_principal_iff.mpr (hU (ht (ge_mem_nhds hc))))
  change Tendsto f U (𝓝 ν) at hν
  suffices μ = ν from this ▸ hν
  have he := tendsto_nhds_unique (ht.mono_left hU)
    ((FiniteMeasure.continuous_mass.tendsto ν).comp hν)
  apply FiniteMeasure.toMeasure_injective
  refine Measure.eq_of_le_of_measure_univ_eq (Measure.le_iff.mpr ?_) ?_
  · intro s hs
    by_contra! hlt
    obtain ⟨V,hV,hVo,hVν⟩ := Measure.OuterRegular.outerRegular hs _ hlt
    obtain ⟨K,hK,hKc,hKμ⟩ := hVo.exists_lt_isCompact (hVν.trans_le (measure_mono hV))
    obtain ⟨W,hW,hKW,hWV⟩ := normal_exists_closure_subset hKc.isClosed hVo hK
    refine hKμ.not_ge ((measure_mono hKW).trans ((h W hW).trans ?_))
    calc
      _ ≤ liminf (fun i => (f i).toMeasure W) (U : Filter ι) := liminf_le_liminf_of_le hU
      _ ≤ limsup (fun i => (f i).toMeasure W) (U : Filter ι) := liminf_le_limsup
      _ ≤ limsup (fun i => (f i).toMeasure (closure W)) (U : Filter ι) :=
        limsup_le_limsup (Eventually.of_forall fun _ => measure_mono subset_closure)
      _ ≤ ν.toMeasure (closure W) :=
        FiniteMeasure.limsup_measure_closed_le_of_tendsto hν isClosed_closure
      _ ≤ ν.toMeasure V := measure_mono hWV
  · simpa [FiniteMeasure.mass] using congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) he

lemma tendsto_finiteMeasure_of_open [OpensMeasurableSpace α]
    (ht : Tendsto (fun i => (f i).toMeasure univ) l (𝓝 (μ.toMeasure univ)))
    (h : ∀ s, IsOpen s → μ.toMeasure s ≤ liminf (fun i => (f i).toMeasure s) l) :
    Tendsto f l (𝓝 μ) := by
  refine FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr fun g => ?_
  let p : α → Icc (-‖g‖) ‖g‖ := fun x => ⟨g x, abs_le.mp (g.norm_coe_le_norm x)⟩
  have hp : Continuous p := g.continuous.subtype_mk _
  have hg : Tendsto (fun i => (f i).map p) l (𝓝 (μ.map p)) := by
    apply port_compact
    · refine ENNReal.tendsto_coe.mp ?_
      simpa [FiniteMeasure.mass, FiniteMeasure.map,
        Measure.map_apply hp.measurable MeasurableSet.univ] using ht
    · intro s hs
      simpa [FiniteMeasure.map, Measure.map_apply hp.measurable hs.measurableSet] using
        h _ (hs.preimage hp)
  let b := BoundedContinuousFunction.mkOfCompact
    (⟨Subtype.val, continuous_subtype_val⟩ : C(Icc (-‖g‖) ‖g‖, ℝ))
  have he (ν : FiniteMeasure α) :
      ∫ x, b x ∂(ν.map p).toMeasure = ∫ x, g x ∂ν.toMeasure :=
    integral_map hp.measurable.aemeasurable b.continuous.aestronglyMeasurable
  simpa only [he] using FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hg b

end OAI.NumberTheory.BSD
