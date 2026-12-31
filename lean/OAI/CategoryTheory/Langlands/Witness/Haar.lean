module

public import OAI.MeasureTheory.Langlands.HaarProb

import Mathlib.MeasureTheory.Measure.ContinuousPreimage
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Measure lemmas used for approximate witnesses and correction

Averaging translates against an arbitrary probability measure;
continuity in measure; finite continuity partitions subordinate
to neighborhoods on a compact metrizable group.
-/

public section

open MeasureTheory Filter Set
open scoped Topology symmDiff

namespace OAI.CategoryTheory.Langlands.Witness

open MeasureTheory.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    [SecondCountableTopology G]

theorem haar_le_of_all (ν : Measure G) [IsProbabilityMeasure ν] {D : Set G}
    (hD : MeasurableSet D) (c : ℝ)
    (h : ∀ g : G, ν.real ((· * g) ⁻¹' D) ≤ c) :
    (haarProb G).real D ≤ c := by
  have hc : 0 ≤ c := measureReal_nonneg.trans (h 1)
  let T := (fun p : G × G => p.1 * p.2) ⁻¹' D
  have hT : MeasurableSet T := hD.preimage (by fun_prop)
  rw [measureReal_def, ← ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hc]
  calc
    _ = (ν.prod (haarProb G)) T := by
      rw [Measure.prod_apply hT]
      change _ = ∫⁻ g, haarProb G ((g * ·) ⁻¹' D) ∂ν
      simp
    _ ≤ ∫⁻ _, ENNReal.ofReal c ∂(haarProb G) := by
      rw [Measure.prod_apply_symm hT]
      exact lintegral_mono fun g =>
        (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hc).mpr (h g)
    _ = _ := by simp

theorem exists_dense :
    ∃ T : ℕ → Set G, (∀ n, MeasurableSet (T n)) ∧
      ∀ D : Set G, MeasurableSet D → ∀ ε > 0, ∃ n, (haarProb G).real (D ∆ T n) < ε := by
  obtain ⟨A, hA, hd⟩ := exists_countable_measureDense (haarProb G)
  obtain ⟨D, hD, -⟩ := hd.approx ∅ .empty (measure_ne_top _ _) _ zero_lt_one
  obtain ⟨T, rfl⟩ := hA.exists_eq_range ⟨D, hD⟩
  refine ⟨T, fun n => hd.measurable _ (mem_range_self _), fun E hE ε hε => ?_⟩
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hd.approx E hE (measure_ne_top _ _) ε hε
  exact ⟨n, (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp hn⟩

omit [SecondCountableTopology G] in
theorem tendsto_shift {D : Set G} (hD : MeasurableSet D) (g : G) :
    Tendsto (fun h =>
      (haarProb G).real (((· * h) ⁻¹' D) ∆ ((· * g) ⁻¹' D))) (𝓝 g) (𝓝 0) := by
  let f : C(G, C(G, G)) := (ContinuousMap.mk (fun p : G × G => p.2 * p.1) (by fun_prop)).curry
  have hf h : MeasurePreserving (f h) (haarProb G) (haarProb G) :=
    measurePreserving_mul_right _ _
  have hh := tendsto_measure_symmDiff_preimage_nhds_zero (f.continuous.tendsto g)
    (Eventually.of_forall hf) (hf g) hD.nullMeasurableSet (measure_ne_top _ _)
  have hreal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hh
  rw [ENNReal.toReal_zero] at hreal
  exact hreal

omit [SecondCountableTopology G] in
theorem exists_buffer [T2Space G] {A : Set G} (h : haarProb G (frontier A) = 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ D : Set G, IsCompact D ∧ Disjoint (closure A) D ∧
      1 ≤ (haarProb G).real A + (haarProb G).real D + ε := by
  obtain ⟨D, hD, hc, -, hμ⟩ := isClosed_closure.measurableSet.compl.exists_isCompact_isClosed_lt_add
    (μ := haarProb G) (A := (closure A)ᶜ)
    (measure_ne_top _ _) (ENNReal.ofReal_pos.mpr he).ne'
  refine ⟨D, hc, disjoint_left.mpr (fun _ ha hd => hD hd ha), ?_⟩
  have hr : (haarProb G).real (closure A)ᶜ ≤ (haarProb G).real D + ε := by
    have hl := ENNReal.toReal_mono (by finiteness) hμ.le
    rwa [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal he.le] at hl
  rw [probReal_compl_eq_one_sub isClosed_closure.measurableSet] at hr
  change 1 - (haarProb G (closure A)).toReal ≤ _ at hr
  rw [measure_closure_of_null_frontier h] at hr
  rw [add_assoc]
  exact (sub_le_iff_le_add'.mp hr)

theorem exists_partition [T2Space G] (U : G → Set G)
    (h : ∀ x, U x ∈ 𝓝 x) :
    ∃ (n : ℕ) (V : Fin n → Set G) (c : Fin n → G),
      (∀ i, MeasurableSet (V i)) ∧
      (∀ i, haarProb G (frontier (V i)) = 0) ∧
      Pairwise (Function.onFun Disjoint V) ∧
      (⋃ i, V i) = univ ∧ (∀ i, V i ⊆ U (c i)) := by
  classical
  let := TopologicalSpace.metrizableSpaceMetric G
  have hex x : ∃ B ∈ 𝓝 x, (MeasurableSet B ∧ haarProb G (frontier B) = 0) ∧ B ⊆ U x := by
    obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp (h x)
    obtain ⟨s, hs, hb⟩ := exists_null_frontier_thickening (haarProb G) {x} hr
    rw [Metric.thickening_singleton] at hb
    exact ⟨_, Metric.ball_mem_nhds x hs.1, ⟨measurableSet_ball, hb⟩,
      (Metric.ball_subset_ball hs.2.le).trans hr'⟩
  choose B hb hb' hsub using hex
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover B (fun x _ => hb x)
  let c i := ((Fintype.equivFin t).symm i).val
  let f i := B (c i)
  have hgood i : MeasurableSet (disjointed f i) ∧ haarProb G (frontier (disjointed f i)) = 0 :=
    disjointedRec (f := f) (p := fun A => MeasurableSet A ∧ haarProb G (frontier A) = 0)
      (fun _ j ⟨hm, hh⟩ =>
        ⟨MeasurableSet.inter hm (hb' (c j)).1.compl,
          null_frontier_inter (s' := (f j)ᶜ) hh (by rw [frontier_compl]; exact (hb' _).2)⟩)
      (hb' (c i))
  refine ⟨_, disjointed f, c, fun i => (hgood i).1, fun i => (hgood i).2,
    disjoint_disjointed f, ?_, fun i => (disjointed_subset f i).trans (hsub (c i))⟩
  rw [iUnion_disjointed]
  refine univ_subset_iff.mp (ht.trans (iUnion₂_subset fun x hx => ?_))
  obtain ⟨i, hi⟩ := (Fintype.equivFin t).symm.surjective ⟨x, hx⟩
  have : c i = x := congrArg Subtype.val hi
  rw [← this]
  exact subset_iUnion f i

end OAI.CategoryTheory.Langlands.Witness
