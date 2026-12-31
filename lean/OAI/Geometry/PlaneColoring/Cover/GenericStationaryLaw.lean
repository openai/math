module

public import OAI.Geometry.PlaneColoring.StationaryLaw
public import Mathlib.Topology.Baire.CompleteMetrizable
import OAI.Analysis.CircleDomains.Probability.PolishProbabilityProof

/-!
# A generic stationary law

For countably many closed tests, choose a stationary law at which their
probabilities are all continuous on the stationary subspace.
-/

public section

noncomputable section

open Set Filter _root_.Topology TopologicalSpace _root_.MeasureTheory
open scoped ENNReal
namespace OAI.Geometry.PlaneColoring.Cover

local instance : PolishSpace (ProbabilityMeasure Cover) :=
  (CircleDomainRigidity.polishProbabilityLaws Cover).1

lemma isClosed_stationary :
    IsClosed {μ : ProbabilityMeasure Cover | Stationary μ} := by
  have he (μ : ProbabilityMeasure Cover) (z : Site) :
      MeasurePreserving (fun H : Cover => H.shift (Site.vec z)) μ μ ↔
        μ.map (fun H => H.shift (Site.vec z)) = μ := by
    rw [← ProbabilityMeasure.toMeasure_injective.eq_iff, ProbabilityMeasure.toMeasure_map]
    exact ⟨fun h => h.map_eq, fun h => ⟨(continuous_shift _).measurable, h⟩⟩
  simp_rw [Stationary, he, ofPred_forall]
  exact isClosed_iInter fun z => isClosed_eq
    (ProbabilityMeasure.continuous_map (continuous_shift _)) continuous_id

lemma residual_continuousAt {X : Type*} [TopologicalSpace X] {f : X → ℝ≥0∞}
    (hf : UpperSemicontinuous f) : ∀ᶠ x in residual X, ContinuousAt f x := by
  let g := denseSeq ℝ≥0∞
  let U n := f ⁻¹' Iio (g n)
  have ha : ∀ᶠ x in residual X, ∀ n, x ∈ U n ∨ x ∉ closure (U n) := by
    refine eventually_countable_forall.mpr fun n =>
      residual_of_dense_open ((hf.isOpen_preimage _).union isClosed_closure.isOpen_compl) ?_
    intro x
    change x ∈ closure (U n ∪ (closure (U n))ᶜ)
    rw [closure_union]
    exact (em _).imp_right fun h => subset_closure h
  filter_upwards [ha] with x hx
  refine tendsto_order.mpr ⟨?_, fun b hb => (hf.isOpen_preimage b).mem_nhds hb⟩
  intro a ha
  obtain ⟨_, ⟨n, rfl⟩, hn, hn'⟩ := Dense.exists_between (denseRange_denseSeq ℝ≥0∞) ha
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds
    ((hx n).resolve_left (not_lt_of_ge hn'.le))] with y hy
  exact hn.trans_le (le_of_not_gt (fun h => hy (subset_closure h)))

@[expose] def Stable (μ : ProbabilityMeasure Cover) (A : Set Cover) : Prop :=
  ∀ ν : ℕ → ProbabilityMeasure Cover, (∀ n, Stationary (ν n)) →
    Tendsto ν atTop (𝓝 μ) →
    Tendsto (fun n => (ν n : Measure Cover) A) atTop (𝓝 ((μ : Measure Cover) A))

lemma generic_law (law : HasLaw) {ι : Type*} [Countable ι] (A : ι → Set Cover)
    (hA : ∀ i, IsClosed (A i)) :
    ∃ μ : ProbabilityMeasure Cover, Stationary μ ∧ ∀ i, Stable μ (A i) := by
  let S := {μ : ProbabilityMeasure Cover | Stationary μ}
  have : PolishSpace S := isClosed_stationary.polishSpace
  have : Nonempty S := Set.nonempty_coe_sort.mpr law
  let f (i : ι) (μ : S) := (μ.1 : Measure Cover) (A i)
  have hsc (i : ι) : UpperSemicontinuous
      (fun μ : ProbabilityMeasure Cover => (μ : Measure Cover) (A i)) :=
    upperSemicontinuous_iff_limsup_le.mpr fun _ =>
      ProbabilityMeasure.limsup_measure_closed_le_of_tendsto tendsto_id (hA i)
  have h : ∀ᶠ μ in residual S, ∀ i, ContinuousAt (f i) μ :=
    eventually_countable_forall.mpr fun i => residual_continuousAt
      ((hsc i).comp continuous_subtype_val)
  obtain ⟨μ,hμ⟩ := (dense_of_mem_residual h).nonempty
  refine ⟨μ, μ.2, fun i ν hs ht => ?_⟩
  have ht' : Tendsto (fun n => (⟨ν n, hs n⟩ : S)) atTop (𝓝 μ) :=
    tendsto_subtype_rng.mpr ht
  exact (hμ i).tendsto.comp ht'

end OAI.Geometry.PlaneColoring.Cover
