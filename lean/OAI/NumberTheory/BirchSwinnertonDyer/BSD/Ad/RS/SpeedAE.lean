module
public import OAI.NumberTheory.BirchSwinnertonDyer.Speed
public import OAI.NumberTheory.BirchSwinnertonDyer.Lip
public import Mathlib.Analysis.Calculus.Rademacher
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.MetricDifferentiability.SpeedProof

/-! # Metric differentiability almost everywhere
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
open Set Filter Topology Metric
open MeasureTheory
open scoped NNReal ENNReal Real

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [MetricSpace M]
  {μ : Measure E} [μ.IsAddHaarMeasure]
  {f : E → M} {s : Set E}

lemma ae_hasSpeed (f : E → M) : ∀ᵐ x ∂μ, LipAt f x → HasSpeed f x := by
  exact MetricDifferentiability.main μ f


lemma ae_hasSpeed_of_lip (hf : ∀ x ∈ s, LipAt f x) :
    ∀ᵐ x ∂μ.restrict s, HasSpeed f x := by
  let u := {x | LipAt f x}
  refine ae_mono (Measure.restrict_mono (s':=u) (fun x hx ↦ hf x hx) le_rfl) ?_
  exact (ae_restrict_iff' isOpen_lipAt.measurableSet).mpr (ae_hasSpeed f)

lemma aemeasurable_speed (hf : ∀ x ∈ s, LipAt f x) (v : E) :
    AEMeasurable (fun x ↦ speed f x v) (μ.restrict s) := by
  classical
  let u := {x | LipAt f x}
  have hu : MeasurableSet u := isOpen_lipAt.measurableSet
  let p (t : ℝ) := u ∩ (· + t • v) ⁻¹' u
  let g (t : ℝ) (x : E) := dist (f (x+t • v)) (f x) / t
  have hc t : ContinuousOn (g t) (p t) := fun x hx ↦
    ((((LipAt.continuousAt hx.2).comp (f:=(· + t • v)) (continuousAt_id.add continuousAt_const)).dist
      (LipAt.continuousAt hx.1)).div_const t).mono_left nhdsWithin_le_nhds
  have hm t : Measurable ((p t).piecewise (g t) (fun _ ↦ 0)) :=
    (hc t).measurable_piecewise continuousOn_const (hu.inter (hu.preimage (measurable_id.add_const _)))
  refine AEMeasurable.mono_measure ?_ (Measure.restrict_mono (s':=u) (fun x hx ↦ hf x hx) le_rfl)
  refine aemeasurable_of_tendsto_metrizable_ae (𝓝[>] 0) (fun t ↦ (hm t).aemeasurable) ((ae_restrict_iff' hu).mpr ?_)

  filter_upwards [ae_hasSpeed f] with x h hx
  refine ((h hx).tendsto_speed v).congr' ?_
  filter_upwards [(tendsto_ray x v).eventually (LipAt.eventually hx)] with t ht
  rw [piecewise_eq_of_mem _ _ _ (show x ∈ p t from ⟨hx,ht⟩)]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
