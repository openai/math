module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.SetAlgebra

/-!
# The algebra of measurable continuity sets
-/

@[expose] public section

noncomputable section

namespace OAI.MeasureTheory.Langlands

open _root_.MeasureTheory Set Topology Filter MeasurableSpace

variable {S : Type*} [MeasurableSpace S] [TopologicalSpace S]

def continuityAlg (μ : Measure S) : Set (Set S) :=
  {s | MeasurableSet s ∧ μ (frontier s) = 0}

namespace continuityAlg

variable (μ : Measure S)

theorem alg : IsSetAlgebra (continuityAlg μ) where
  empty_mem := ⟨MeasurableSet.empty, by simp⟩
  compl_mem _ h := ⟨h.1.compl, by rw [frontier_compl, h.2]⟩
  union_mem s t h k :=
    ⟨h.1.union k.1, measure_mono_null ((frontier_union_subset s t).trans
      (union_subset_union inter_subset_left inter_subset_right))
      (measure_union_null h.2 k.2)⟩

open TopologicalSpace hiding generateFrom

theorem closed_approx [SFinite μ] [PseudoMetrizableSpace S] [OpensMeasurableSpace S]
    {s : Set S} (hs : IsClosed s) :
    ∃ t : ℕ → Set S, s = ⋂ n, t n ∧ ∀ n, t n ∈ continuityAlg μ ∧ IsOpen (t n) := by
  let := pseudoMetrizableSpacePseudoMetric S
  obtain ⟨r,hr,h⟩ := exists_null_frontiers_thickening μ s
  refine ⟨fun n ↦ Metric.thickening (r n) s, ?_, fun n ↦
    ⟨⟨Metric.isOpen_thickening.measurableSet, (h n).2⟩, Metric.isOpen_thickening⟩⟩
  refine hs.closure_eq.symm.trans ((Metric.closure_eq_iInter_thickening' s (range r)
    (by rintro _ ⟨n,rfl⟩; exact (h n).1) ?_).trans (by simp))
  intro ε hε
  obtain ⟨n,hn⟩ := (hr.eventually (gt_mem_nhds hε)).exists
  exact ⟨r n, mem_range_self _, (h n).1, le_of_lt hn⟩

theorem gen [SFinite μ] [PseudoMetrizableSpace S] [BorelSpace S] :
    generateFrom (continuityAlg μ) = ‹MeasurableSpace S› := by
  refine le_antisymm (generateFrom_le fun _ h ↦ h.1)
    ((BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed).le.trans
      (generateFrom_le fun s hs ↦ ?_))
  obtain ⟨t,rfl,ht⟩ := closed_approx μ hs
  exact MeasurableSet.iInter fun n ↦ measurableSet_generateFrom (ht n).1

theorem preimage {T : Type*} [TopologicalSpace T] [MeasurableSpace T] {f : S → T}
    (hf : Continuous f) (hm : Measurable f) {s} (hs : s ∈ continuityAlg (μ.map f))
    [OpensMeasurableSpace T] :
    f ⁻¹' s ∈ continuityAlg μ :=
  ⟨hs.1.preimage hm, measure_mono_null (hf.frontier_preimage_subset _)
    ((μ.map_apply hm isClosed_frontier.measurableSet).symm.trans hs.2)⟩

open scoped ENNReal

private theorem tendsto_ceiling {I : Type*} {l : Filter I} {w : I → ℝ≥0∞} {a}
    (hw : limsup w l ≤ a) : Tendsto (fun i ↦ max (w i) a) l (𝓝 a) :=
  tendsto_order.2 ⟨fun _ h ↦ .of_forall fun _ ↦ h.trans_le (le_max_right ..), fun _ h ↦
    (eventually_lt_of_limsup_lt (hw.trans_lt h)).mono fun _ hi ↦ max_lt hi h⟩

/-- Portmanteau on continuity sets for finite measures. -/
theorem tendsto [OpensMeasurableSpace S] [HasOuterApproxClosed S]
    {I : Type*} {l : Filter I} {w : I → FiniteMeasure S} {v : FiniteMeasure S}
    (hw : Tendsto w l (𝓝 v)) {s} (hs : s ∈ continuityAlg v) :
    Tendsto (fun i ↦ (w i : Measure S) s) l (𝓝 ((v : Measure S) s)) := by
  let e (n : FiniteMeasure S) := (n : Measure S)
  have hu : Tendsto (fun i ↦ e (w i) univ) l (𝓝 (e v univ)) := by
    simp only [e, ← FiniteMeasure.ennreal_mass]
    exact ENNReal.tendsto_coe.2 (FiniteMeasure.continuous_mass.continuousAt.tendsto.comp hw)
  have h {t} (ht : t ∈ continuityAlg v) :
      Tendsto (fun i ↦ max (e (w i) t) (e v t)) l (𝓝 (e v t)) := by
    apply tendsto_ceiling
    calc
      _ ≤ limsup (fun i ↦ e (w i) (closure t)) l :=
        limsup_le_limsup (.of_forall fun _ ↦ measure_mono subset_closure)
      _ ≤ e v (closure t) :=
        FiniteMeasure.limsup_measure_closed_le_of_tendsto hw isClosed_closure
      _ ≤ e v t := by
        rw [closure_eq_self_union_frontier]
        exact (measure_union_le ..).trans (by unfold e; rw [ht.2, add_zero])
  have hc (n) : e n univ - e n sᶜ = e n s := by
    rw [← measure_compl hs.1.compl (measure_ne_top _ _), compl_compl]
  have low := ENNReal.Tendsto.sub hu (h ((alg _).compl_mem hs))
    (.inl (measure_ne_top _ _))
  rw [hc] at low
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le low (h hs)
    (fun i ↦ (tsub_le_tsub_left (le_max_left ..) _).trans_eq (hc (w i))) (fun _ ↦ le_max_left ..)

end continuityAlg

end OAI.MeasureTheory.Langlands
