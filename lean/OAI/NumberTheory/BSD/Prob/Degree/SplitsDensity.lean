module

public import OAI.NumberTheory.BSD.Prob.Degree.Splits
public import OAI.NumberTheory.BSD.Prob.Degree.RegularUSC
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import OAI.NumberTheory.BSD.Prob.Label.Basic
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym

/-!
# Density of degree and call on label events

For a degree that is upper semicontinuous on its regular set, with a splitting label,
there are integrable Radon-Nikodym
densities for degrees and calls, relative to absolute event mass. In particular
degree and call are countably additive on event summands.
-/

@[expose] public section
noncomputable section

open Set Filter OAI.NumberTheory.HeckeWeil.AR MeasureTheory
open scoped ENNReal Topology

namespace OAI.NumberTheory.BSD

/-! ### Real additive set functions -/

variable {α : Type*} [MeasurableSpace α] {ι : Type*}

/-- Finite additivity (implies empty-set condition). -/
def EventAdditive (d : Set α → ℝ) : Prop :=
  ∀ ⦃s t⦄, MeasurableSet s → MeasurableSet t → Disjoint s t → d (s ∪ t) = d s + d t

namespace EventAdditive
variable {d : Set α → ℝ}

lemma empty (h : EventAdditive d) : d ∅ = 0 := by
  simpa using h MeasurableSet.empty MeasurableSet.empty (by simp)

lemma sdiff (h : EventAdditive d) {s t : Set α} (hs : MeasurableSet s)
    (ht : MeasurableSet t) (hst : t ⊆ s) : d (s \ t) = d s - d t := by
  rw [eq_sub_iff_add_eq, ← h (hs.diff ht) ht disjoint_sdiff_left, sdiff_union_of_subset hst]

lemma biUnion_finset (h : EventAdditive d) {s : ι → Set α} {T : Finset ι}
    (hd : (T : Set ι).PairwiseDisjoint s)
    (hm : ∀ i ∈ T, MeasurableSet (s i)) :
    d (⋃ i ∈ T, s i) = ∑ i ∈ T, d (s i) := by
  classical
  induction T using Finset.induction with
  | empty => simp [h.empty]
  | @insert i T hi ih =>
    have sub : (T : Set ι) ⊆ (↑(insert i T) : Set ι) := Finset.subset_insert i T
    have hm' : ∀ j ∈ T, MeasurableSet (s j) := fun j hj => hm j (sub hj)
    have hi' : i ∈ insert i T := Finset.mem_insert_self ..
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi,
      h (hm i hi') (T.measurableSet_biUnion hm'), ih (hd.subset sub) hm']
    simp only [disjoint_iUnion_right]
    intro j hj
    exact hd hi' (sub hj) (by rintro rfl; exact hi hj)

variable {μ : Measure α} [IsFiniteMeasure μ]

lemma hasSum (h : EventAdditive d)
    (hc : Tendsto d (comap μ.real (𝓝 0)) (𝓝 0))
    [Countable ι] {s : ι → Set α} (hm : ∀ i, MeasurableSet (s i))
    (hd : Pairwise (Function.onFun Disjoint s)) :
    HasSum (fun i => d (s i)) (d (⋃ i, s i)) := by
  classical
  let U := ⋃ i, s i
  let T (t : Finset ι) := ⋃ i ∈ t, s i
  have hU : (⋃ t, T t) = U := by
    refine Subset.antisymm ?_ ?_
    · exact iUnion_subset fun t =>
        iUnion_subset fun i => iUnion_subset fun _ => subset_iUnion s i
    · exact iUnion_subset fun i => subset_iUnion_of_subset ({i} : Finset ι) (by simp [T])
  have sub (t) : T t ⊆ U := hU ▸ subset_iUnion T t
  have hm' (t) : MeasurableSet (T t) := Finset.measurableSet_biUnion t (fun i _ => hm i)
  have hT : Monotone T := fun t t' he => biUnion_mono he (fun _ _ => subset_rfl)
  have hμ : Tendsto (μ.real ∘ T) atTop (𝓝 (μ.real U)) := by
    rw [← hU]
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hT)
  have ht : Tendsto (fun t => d (U \ T t)) atTop (𝓝 0) := by
    refine hc.comp (tendsto_comap_iff.mpr ?_)
    simp only [Function.comp_def, fun t => measureReal_sdiff (sub t) (hm' t)
      (measure_ne_top μ _)]
    simpa using hμ.const_sub (μ.real U)
  have eq (t) : d (U \ T t) = d U - ∑ i ∈ t, d (s i) := by
    rw [h.sdiff (.iUnion hm) (hm' t) (sub t)]
    congr 1
    exact h.biUnion_finset (fun _ _ _ _ ne => hd ne) (fun i _ => hm i)
  change Tendsto (fun t : Finset ι => ∑ i ∈ t, d (s i)) atTop (𝓝 (d U))
  simpa [eq] using ht.const_sub (d U)

lemma exists_density (h : EventAdditive d)
    (hc : Tendsto d (comap μ.real (𝓝 0)) (𝓝 0)) :
    ∃ f, Measurable f ∧ Integrable f μ ∧ ∀ s, MeasurableSet s →
      d s = ∫ a in s, f a ∂μ := by
  classical
  let ν : SignedMeasure α :=
    { measureOf' := fun s => if MeasurableSet s then d s else 0
      empty' := by simp [h.empty]
      not_measurable' := fun _ hs => ite_eq_right hs
      m_iUnion' := by
        intro s hm hd
        simpa only [hm, MeasurableSet.iUnion hm, ↓reduceIte] using h.hasSum hc hm hd }
  have νeq (s) (hs : MeasurableSet s) : ν s = d s := ite_eq_left hs
  have hac : ν ≪ᵥ μ.toENNRealVectorMeasure := by
    intro s hs
    by_cases hm : MeasurableSet s
    · rw [Measure.toENNRealVectorMeasure_apply_measurable hm] at hs
      rw [νeq _ hm]
      have hi : Tendsto (fun _ : Unit => s) (pure ()) (comap μ.real (𝓝 0)) := by
        apply tendsto_comap_iff.mpr
        simp only [Function.comp_def, measureReal_def, hs, ENNReal.toReal_zero]
        exact tendsto_const_nhds
      exact tendsto_nhds_unique tendsto_const_nhds (hc.comp hi)
    exact ite_eq_right hm
  have hr := ν.integrable_rnDeriv μ
  refine ⟨_, ν.measurable_rnDeriv μ, hr, fun s hs => ?_⟩
  rw [← withDensityᵥ_apply hr hs, ν.withDensityᵥ_rnDeriv_eq μ hac, νeq s hs]

end EventAdditive

namespace Degree

variable {L : Type*} [RankLat L] {D : Degree L}

lemma RegularUSC.callOn_tendsto_bot (h : D.RegularUSC) (t : ℝ) :
    Tendsto (fun x => D.callOn x t) (𝓝 ⊥) (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun a ha => Eventually.of_forall fun x => ha.trans_le (D.callOn_nonneg ..), ?_⟩
  intro ε hε
  have hb : (D.shift (-t)).d ⊥ < ε / 2 := by rw [d_bot]; exact half_pos hε
  have hn := eventually_nhdsWithin_iff.mp ((h.shift _).usc _ D.reg_bot _ hb)
  obtain ⟨δ, hδ, hi⟩ := Metric.mem_nhds_iff.mp hn
  filter_upwards [Metric.ball_mem_nhds (⊥ : L) hδ] with x hx
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply D.callOn_le
  intro y hy hyx
  rw [Metric.mem_ball, dist_bot] at hx
  have hyδ : y ∈ Metric.ball ⊥ δ := by
    rw [Metric.mem_ball, dist_bot]
    exact (len_mono hyx).trans_lt hx
  rw [sub_eq_add_neg, ← neg_mul, ← D.d_shift hy]
  exact (hi hyδ hy).le

/-! ### Additivity -/

variable {x : Label L α}

lemma reg_ev (hx : x.All D.Splits) (s) : D.reg (x.ev s) :=
  (hx s).yes

private lemma ev_le_no (x : Label L α) {s t} (hs : MeasurableSet s) (hd : Disjoint s t) :
    x.ev t ≤ (x.cell s).no := by
  simpa [Label.ev, x.cell_compl hs] using x.ev_mono hd.subset_compl_left

lemma eventAdditive_d (hx : x.All D.Splits) :
    EventAdditive fun s => D.d (x.ev s) := by
  intro s t hs _ hd
  simp only [x.ev_union]
  exact (hx s).d_sup (reg_ev hx _) (reg_ev hx _) le_rfl (ev_le_no x hs hd)

lemma eventAdditive_call (hx : x.All D.Splits) (r : ℝ) :
    EventAdditive fun s => D.callOn (x.ev s) r := by
  intro s t hs _ hd
  simp only [x.ev_union]
  exact (hx s).callOn_sup le_rfl (ev_le_no x hs hd) r

lemma eventAdditive_put (hx : x.All D.Splits) (r : ℝ) :
    EventAdditive fun s => D.putOn (x.ev s) r := by
  intro s t hs _ hd
  simp only [x.ev_union]
  exact (hx s).putOn_sup (reg_ev hx _) (reg_ev hx _) le_rfl (ev_le_no x hs hd) r

/-! ### Continuity -/

private lemma tendsto_cell (x : Label L α) :
    Tendsto x.cell (comap x.mass.real (𝓝 0)) (𝓝 ⊥) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [(Cell.comm_bot _).dist_eq, Cell.yes_bot, dist_bot, Label.yes_cell, Label.len_ev]
  exact tendsto_comap

namespace RegularUSC

lemma tendsto_d_yes (h : D.RegularUSC) {p : Cell L} (hp : D.Splits p)
    {l : Filter ι} {f : ι → Cell L}
    (hf : ∀ᶠ i in l, D.Splits (f i)) (ht : Tendsto f l (𝓝 p)) :
    Tendsto (fun i => D.d (f i).yes) l (𝓝 (D.d p.yes)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hn : D.d p.no < D.d ⊤ - a := by linarith only [hp.d_add, ha]
    have hi := eventually_nhdsWithin_iff.mp (h.usc _ hp.no _ hn)
    filter_upwards [ht.no.eventually hi, hf] with i hii hfi
    linarith only [hfi.d_add, hii hfi.no]
  · intro a ha
    have hi := eventually_nhdsWithin_iff.mp (h.usc _ hp.yes _ ha)
    filter_upwards [ht.yes.eventually hi, hf] with i hii hfi
    exact hii hfi.yes

lemma tendsto_d_ev (h : D.RegularUSC) (hx : x.All D.Splits) :
    Tendsto (fun s => D.d (x.ev s)) (comap x.mass.real (𝓝 0)) (𝓝 0) := by
  simpa [Label.ev] using h.tendsto_d_yes D.splits_bot (Eventually.of_forall hx) (tendsto_cell x)

lemma tendsto_call_ev (h : D.RegularUSC) (x : Label L α) (r : ℝ) :
    Tendsto (fun s => D.callOn (x.ev s) r) (comap x.mass.real (𝓝 0)) (𝓝 0) :=
  (h.callOn_tendsto_bot r).comp (tendsto_cell x).yes

lemma tendsto_put_ev (h : D.RegularUSC) (hx : x.All D.Splits) (r : ℝ) :
    Tendsto (fun s => D.putOn (x.ev s) r) (comap x.mass.real (𝓝 0)) (𝓝 0) := by
  simp only [putOn_eq, Label.len_ev]
  have ht : Tendsto x.mass.real (comap x.mass.real (𝓝 0)) (𝓝 0) :=
    tendsto_comap
  simpa using ((h.tendsto_call_ev x r).sub (h.tendsto_d_ev hx)).add (ht.const_mul r)

/-! ### Densities -/

lemma exists_density (h : D.RegularUSC) (hx : x.All D.Splits) :
    ∃ f, Measurable f ∧ Integrable f x.mass ∧ ∀ s, MeasurableSet s →
      D.d (x.ev s) = ∫ a in s, f a ∂x.mass :=
  (eventAdditive_d hx).exists_density (h.tendsto_d_ev hx)

lemma hasSum_d_ev (h : D.RegularUSC) (hx : x.All D.Splits)
    [Countable ι] {s : ι → Set α} (hm : ∀ i, MeasurableSet (s i))
    (hd : Pairwise (Function.onFun Disjoint s)) :
    HasSum (fun i => D.d (x.ev (s i))) (D.d (x.ev (⋃ i, s i))) :=
  (eventAdditive_d hx).hasSum (h.tendsto_d_ev hx) hm hd

lemma exists_callDensity (h : D.RegularUSC) (hx : x.All D.Splits) (r : ℝ) :
    ∃ f, Measurable f ∧ Integrable f x.mass ∧ ∀ s, MeasurableSet s →
      D.callOn (x.ev s) r = ∫ a in s, f a ∂x.mass :=
  (eventAdditive_call hx r).exists_density (h.tendsto_call_ev x r)

lemma hasSum_call_ev (h : D.RegularUSC) (hx : x.All D.Splits)
    [Countable ι] {s : ι → Set α} (hm : ∀ i, MeasurableSet (s i))
    (hd : Pairwise (Function.onFun Disjoint s)) (r : ℝ) :
    HasSum (fun i => D.callOn (x.ev (s i)) r) (D.callOn (x.ev (⋃ i, s i)) r) :=
  (eventAdditive_call hx r).hasSum (h.tendsto_call_ev x r) hm hd

lemma exists_putDensity (h : D.RegularUSC) (hx : x.All D.Splits) (r : ℝ) :
    ∃ f, Measurable f ∧ Integrable f x.mass ∧ ∀ s, MeasurableSet s →
      D.putOn (x.ev s) r = ∫ a in s, f a ∂x.mass :=
  (eventAdditive_put hx r).exists_density (h.tendsto_put_ev hx r)

lemma hasSum_put_ev (h : D.RegularUSC) (hx : x.All D.Splits)
    [Countable ι] {s : ι → Set α} (hm : ∀ i, MeasurableSet (s i))
    (hd : Pairwise (Function.onFun Disjoint s)) (r : ℝ) :
    HasSum (fun i => D.putOn (x.ev (s i)) r) (D.putOn (x.ev (⋃ i, s i)) r) :=
  (eventAdditive_put hx r).hasSum (h.tendsto_put_ev hx r) hm hd

end RegularUSC
end Degree
end OAI.NumberTheory.BSD
