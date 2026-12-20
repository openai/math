module
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Topology.Basic
public import Mathlib.Topology.Closure

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal

variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
variable {ι : Type*}

/-- Measurable, with null frontier. -/
structure ContinuitySet (μ : Measure α) (s : Set α) : Prop where
  measurableSet : MeasurableSet s
  null : μ (frontier s) = 0

/-- The measures μ converge (along l) to finite ν on all of its continuity sets.
Equivalent to weak convergence on metrizable targets with Borel σ-algebra. -/
structure WeakLimit (l : Filter ι) (μ : ι → Measure α) (ν : Measure α) : Prop where
  finite : IsFiniteMeasure ν
  apply {s} : ContinuitySet ν s → Tendsto (fun i ↦ μ i s) l (𝓝 (ν s))

namespace ContinuitySet
variable {μ : Measure α} {s t : Set α}

lemma univ : ContinuitySet μ univ := ⟨.univ, by simp⟩
lemma empty : ContinuitySet μ ∅ := ⟨.empty, by simp⟩
lemma compl (h : ContinuitySet μ s) : ContinuitySet μ sᶜ :=
  ⟨h.measurableSet.compl, by rw [frontier_compl, h.null]⟩

lemma inter (hs : ContinuitySet μ s) (ht : ContinuitySet μ t) :
    ContinuitySet μ (s ∩ t) :=
  ⟨hs.measurableSet.inter ht.measurableSet, measure_mono_null
    ((frontier_inter_subset _ _).trans (union_subset_union inter_subset_left inter_subset_right))
    (measure_union_null hs.null ht.null)⟩

lemma union (hs : ContinuitySet μ s) (ht : ContinuitySet μ t) :
    ContinuitySet μ (s ∪ t) := by simpa only [compl_inter, compl_compl] using (hs.compl.inter ht.compl).compl

lemma sdiff (hs : ContinuitySet μ s) (ht : ContinuitySet μ t) :
    ContinuitySet μ (s \ t) := hs.inter ht.compl

lemma mono {ν : Measure α} (h : ContinuitySet μ s) (hle : ν ≤ μ) :
    ContinuitySet ν s :=
  ⟨h.measurableSet, nonpos_iff_eq_zero.mp ((hle _).trans_eq h.null)⟩

lemma add {ν : Measure α} (h : ContinuitySet μ s) (h' : ContinuitySet ν s) :
    ContinuitySet (μ + ν) s :=
  ⟨h.measurableSet, by rw [Measure.add_apply, h.null, h'.null, add_zero]⟩

lemma left {ν : Measure α} (h : ContinuitySet (μ + ν) s) : ContinuitySet μ s :=
  h.mono (le_add_of_nonneg_right bot_le)

lemma right {ν : Measure α} (h : ContinuitySet (μ + ν) s) : ContinuitySet ν s :=
  h.mono (le_add_of_nonneg_left bot_le)

end ContinuitySet

namespace WeakLimit
variable {l : Filter ι} {μ : ι → Measure α} {ν : Measure α}

lemma const (l : Filter ι) (ν : Measure α) [IsFiniteMeasure ν] :
    WeakLimit l (fun _ ↦ ν) ν := ⟨inferInstance, fun _ ↦ tendsto_const_nhds⟩

lemma congr {μ' : ι → Measure α} (h : WeakLimit l μ ν) (he : μ =ᶠ[l] μ') :
    WeakLimit l μ' ν :=
  ⟨h.finite, fun hs ↦ (h.apply hs).congr' (he.mono fun _ e ↦ by rw [e])⟩

lemma monotone {l' : Filter ι} (h : WeakLimit l μ ν) (hle : l' ≤ l) :
    WeakLimit l' μ ν :=
  ⟨h.finite, fun hs ↦ (h.apply hs).mono_left hle⟩

lemma comp {κ : Type*} {k : Filter κ} {f : κ → ι} (h : WeakLimit l μ ν)
    (hf : Tendsto f k l) : WeakLimit k (μ ∘ f) ν :=
  ⟨h.finite, fun hs ↦ (h.apply hs).comp hf⟩

lemma eventually_finite (h : WeakLimit l μ ν) : ∀ᶠ i in l, IsFiniteMeasure (μ i) := by
  have := h.finite
  exact ((h.apply .univ).eventually_lt_const (measure_lt_top _ _)).mono fun _ h ↦ ⟨h⟩

lemma real (h : WeakLimit l μ ν) {s} (hs : ContinuitySet ν s) :
    Tendsto (fun i ↦ (μ i).real s) l (𝓝 (ν.real s)) := by
  have := h.finite
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (h.apply hs)

lemma of_real [∀ i, IsFiniteMeasure (μ i)] [IsFiniteMeasure ν]
    (h : ∀ s, ContinuitySet ν s → Tendsto (fun i ↦ (μ i).real s) l (𝓝 (ν.real s))) :
    WeakLimit l μ ν := by
  refine ⟨inferInstance, fun hs ↦ ?_⟩
  simpa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] using ENNReal.tendsto_ofReal (h _ hs)

lemma add {μ' : ι → Measure α} {ν' : Measure α}
    (h : WeakLimit l μ ν) (h' : WeakLimit l μ' ν') :
    WeakLimit l (fun i ↦ μ i + μ' i) (ν + ν') := by
  have := h.finite
  have := h'.finite
  refine ⟨inferInstance, fun hs ↦ ?_⟩
  simp only [Measure.add_apply]
  exact (h.apply hs.left).add (h'.apply hs.right)

end WeakLimit
end OAI.NumberTheory.BSD.RADCOM
