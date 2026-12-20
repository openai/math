module

public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.MeasureTheory.Integral.Indicator

/-!
# Lattices of observable events

Start with some measurable events in a finite measure space, closed
under unions and intersections (including empty) but *not*
necessarily complements. Close in the metric of measure of symmetric
difference. The closure is closed under countable unions and
intersections; its complemented part is thus a sigma algebra.

An observable is a real function whose strict superlevel events are
in this closure. Observables form a convex cone closed under
a.e. limits (with measurable target).
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM.Trials.Decode

open MeasureTheory Set Filter
open scoped symmDiff Topology

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

def cup (x y : MeasuredSets μ) : MeasuredSets μ :=
  ⟨(x : Set α) ∪ y, x.2.union y.2⟩

def cap (x y : MeasuredSets μ) : MeasuredSets μ :=
  ⟨(x : Set α) ∩ y, x.2.inter y.2⟩

structure Seeds (s : Set (MeasuredSets μ)) : Prop where
  top : ⟨univ, MeasurableSet.univ⟩ ∈ s
  bot : ⟨∅, MeasurableSet.empty⟩ ∈ s
  union_mem {x y} : x ∈ s → y ∈ s → cup x y ∈ s
  inter_mem {x y} : x ∈ s → y ∈ s → cap x y ∈ s

structure Reach (s : Set (MeasuredSets μ)) (X : Set α) : Prop where
  meas : MeasurableSet X
  mem : ⟨X, meas⟩ ∈ closure s

variable {s : Set (MeasuredSets μ)} {x y : Set α}

lemma cap_cont : Continuous (Function.uncurry (cap (μ := μ))) := by
  apply LipschitzWith.continuous (K := 1+1)
  apply LipschitzWith.uncurry
  · intro z x y; rw [ENNReal.coe_one, one_mul]
    exact measure_mono (show ((x : Set α) ∩ z) ∆ (y ∩ z) ⊆ (x : Set α) ∆ y from by grind)
  · intro z x y; rw [ENNReal.coe_one, one_mul]
    exact measure_mono (show ((z : Set α) ∩ x) ∆ (z ∩ y) ⊆ (x : Set α) ∆ y from by grind)

lemma cup_cont : Continuous (Function.uncurry (cup (μ := μ))) := by
  apply LipschitzWith.continuous (K := 1+1)
  apply LipschitzWith.uncurry
  · intro z x y; rw [ENNReal.coe_one, one_mul]
    exact measure_mono (show ((x : Set α) ∪ z) ∆ (y ∪ z) ⊆ (x : Set α) ∆ y from by grind)
  · intro z x y; rw [ENNReal.coe_one, one_mul]
    exact measure_mono (show ((z : Set α) ∪ x) ∆ (z ∪ y) ⊆ (x : Set α) ∆ y from by grind)

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]

lemma tendsto_events [IsFiniteMeasure μ] {f : ι → MeasuredSets μ} {X : MeasuredSets μ}
    (h : ∀ᵐ a ∂μ, ∀ᶠ i in l, a ∈ f i ↔ a ∈ X) :
    Tendsto f l (𝓝 X) := by
  rw [tendsto_iff_edist_tendsto_0]
  rw [← measure_empty (μ := μ)]
  apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure _ MeasurableSet.empty
    (fun i => (f i).2.symmDiff X.2)
  filter_upwards [h] with a ha
  filter_upwards [ha] with i hi
  simp [Set.mem_symmDiff]
  exact ⟨hi.mp, hi.mpr⟩

lemma Reach.of_limit [IsFiniteMeasure μ] [l.NeBot] {f : ι → Set α} (hx : MeasurableSet x)
    (hf : ∀ i, Reach s (f i)) (h : ∀ᵐ a ∂μ, ∀ᶠ i in l, a ∈ f i ↔ a ∈ x) :
    Reach s x :=
  ⟨hx, isClosed_closure.mem_of_tendsto
    (tendsto_events (f := fun i => ⟨_, (hf i).meas⟩) h) (.of_forall fun i => (hf i).mem)⟩

lemma Reach.congr [IsFiniteMeasure μ] (hx : Reach s x) (hy : MeasurableSet y)
    (h : x =ᵐ[μ] y) : Reach s y :=
  Reach.of_limit (l := (atTop : Filter ℕ)) hy (fun _ => hx)
    (h.mono fun _ he => .of_forall fun _ => he.to_iff)

lemma Reach.congr_mem [IsFiniteMeasure μ] (hx : Reach s x) (hy : MeasurableSet y)
    (h : ∀ᵐ a ∂μ, a ∈ x ↔ a ∈ y) : Reach s y :=
  hx.congr hy (h.mono fun _ => propext)

lemma reach_mem (X : MeasuredSets μ) (h : X ∈ s) : Reach s X :=
  ⟨X.2, subset_closure h⟩

omit [MeasurableSpace α] in
lemma mem_iUnion_fin (f : ι → Set α) (a : α) :
    ∀ᶠ t : Finset ι in atTop, a ∈ ⋃ i ∈ t, f i ↔ a ∈ ⋃ i, f i := by
  simp only [mem_iUnion, exists_prop]
  by_cases ha : ∃ i, a ∈ f i
  · obtain ⟨i,hi⟩ := ha
    filter_upwards [eventually_finset_mem_atTop i] with t ht using iff_of_true ⟨i,ht,hi⟩ ⟨i,hi⟩
  · exact .of_forall fun _ => iff_of_false (by grind) ha

namespace Seeds

variable (hs : Seeds s)
include hs

lemma empty : Reach s ∅ := reach_mem _ hs.bot

lemma all : Reach s univ := reach_mem _ hs.top

lemma union (hx : Reach s x) (hy : Reach s y) : Reach s (x ∪ y) :=
  ⟨hx.meas.union hy.meas, map_mem_closure₂ cup_cont hx.mem hy.mem
    (fun _ hx _ hy => hs.union_mem hx hy)⟩

lemma inter (hx : Reach s x) (hy : Reach s y) : Reach s (x ∩ y) :=
  ⟨hx.meas.inter hy.meas, map_mem_closure₂ cap_cont hx.mem hy.mem
    (fun _ hx _ hy => hs.inter_mem hx hy)⟩

lemma iUnion_fin {f : ι → Set α} (h : ∀ i, Reach s (f i)) (t : Finset ι) :
    Reach s (⋃ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hs.empty
  | insert _ _ _ ih => rw [Finset.set_biUnion_insert]; exact hs.union (h _) ih

lemma iInter_fin {f : ι → Set α} (h : ∀ i, Reach s (f i)) (t : Finset ι) :
    Reach s (⋂ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hs.all
  | insert _ _ _ ih => rw [Finset.set_biInter_insert]; exact hs.inter (h _) ih

variable [IsFiniteMeasure μ]

lemma iUnion [Countable ι] {f : ι → Set α} (h : ∀ i, Reach s (f i)) : Reach s (⋃ i, f i) :=
  Reach.of_limit (l := atTop) (.iUnion fun i => (h i).meas)
    (hs.iUnion_fin h) (.of_forall (mem_iUnion_fin f))

lemma iInter [Countable ι] {f : ι → Set α} (h : ∀ i, Reach s (f i)) : Reach s (⋂ i, f i) := by
  refine Reach.of_limit (l := atTop) (.iInter fun i => (h i).meas)
    (hs.iInter_fin h) (.of_forall fun a => ?_)
  simp only [mem_iInter]
  by_cases ha : ∀ i, a ∈ f i
  · exact .of_forall fun _ => iff_of_true (fun i _ => ha i) ha
  · obtain ⟨i,hi⟩ := not_forall.mp ha
    filter_upwards [eventually_finset_mem_atTop i] with t ht using
      iff_of_false (fun k => hi (k _ ht)) ha

@[instance_reducible] def fields : MeasurableSpace α where
  MeasurableSet' x := Reach s x ∧ Reach s xᶜ
  measurableSet_empty := ⟨hs.empty, by simpa using hs.all⟩
  measurableSet_compl _ h := ⟨h.2, by simpa using h.1⟩
  measurableSet_iUnion _ h :=
    ⟨hs.iUnion fun i => (h i).1, by rw [compl_iUnion]; exact hs.iInter fun i => (h i).2⟩

end Seeds

def Seen (s : Set (MeasuredSets μ)) (f : α → ℝ) : Prop :=
  ∀ t, Reach s {a | t < f a}

namespace Seeds

variable [IsFiniteMeasure μ] (hs : Seeds s) {f g : α → ℝ}
include hs

lemma sees (hf : Measurable[hs.fields] f) : Seen s f :=
  fun _ => (hf measurableSet_Ioi).1

lemma seen_const (t : ℝ) : Seen s (fun _ => t) :=
  hs.sees measurable_const

lemma seen_ge (hf : Seen s f) (t : ℝ) : Reach s {a | t ≤ f a} := by
  convert hs.iInter (fun q : {q : ℚ // (q : ℝ) < t} => hf q.1) using 1
  ext a
  simp only [mem_ofPred, mem_iInter, Subtype.forall]
  refine ⟨fun h _ hq => hq.trans_le h, fun k => le_of_not_gt fun h => ?_⟩
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h
  exact (k q hq').not_gt hq

lemma sees_both (hf : Seen s f) (hf' : Seen s (fun a => -f a)) : Measurable[hs.fields] f := by
  apply measurable_of_Ioi
  intro t
  refine ⟨hf _, ?_⟩
  convert hs.seen_ge hf' (-t) using 1
  ext a; simp

omit [IsFiniteMeasure μ] in
lemma seen_indicator (hx : Reach s x) : Seen s (x.indicator (fun _ => 1)) := by
  classical
  intro t
  rcases lt_or_ge t 0 with ht|ht
  · convert hs.all using 1
    ext a; by_cases h : a ∈ x <;> simp [h, ht, ht.trans zero_lt_one]
  rcases lt_or_ge t 1 with hu|hu
  · convert hx using 1
    ext a; by_cases h : a ∈ x <;> simp [h, hu, ht]
  · convert hs.empty using 1
    ext a; by_cases h : a ∈ x <;> simp [h, hu, ht]

lemma seen_add (hf : Seen s f) (hg : Seen s g) : Seen s (fun a => f a + g a) := by
  intro t
  convert hs.iUnion (fun q : ℚ => hs.inter (hf q) (hg (t-q))) using 1
  ext a
  simp only [mem_iUnion, mem_inter_iff, mem_ofPred]
  constructor
  · intro h
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show t - g a < f a by linarith)
    exact ⟨q,hq',by linarith⟩
  · rintro ⟨q,hq,hq'⟩; linarith

lemma seen_mul (hf : Seen s f) {r} (hr : 0 ≤ r) : Seen s (fun a => r * f a) := by
  rcases hr.eq_or_lt with rfl|hr
  · simpa using hs.seen_const 0
  · intro t
    convert hf (t/r) using 1
    ext a
    exact (div_lt_iff₀' hr).symm

lemma seen_sum (t : Finset ι) {F : ι → α → ℝ} (h : ∀ i, Seen s (F i)) :
    Seen s (fun a => ∑ i ∈ t, F i a) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hs.seen_const 0
  | insert i _ hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact hs.seen_add (h _) ih

lemma seen_lt (hf : Seen s f) (hg : Measurable[hs.fields] g) :
    Reach s {a | g a < f a} := by
  convert hs.seen_add (hs.sees hg.neg) hf 0 using 1
  ext; simp

lemma seen_limit {F : ℕ → α → ℝ} (h : ∀ n, Seen s (F n)) (hf : Measurable f)
    (hl : ∀ᵐ a ∂μ, Tendsto (fun n => F n a) atTop (𝓝 (f a))) : Seen s f := by
  intro t
  refine (hs.iUnion fun q : {q : ℚ // t < (q : ℝ)} =>
    hs.iUnion fun n : ℕ => hs.iInter fun i : {i // n ≤ i} => h i.1 q.1).congr_mem
    (measurableSet_lt measurable_const hf) ?_
  filter_upwards [hl] with a ha
  simp only [mem_iUnion, mem_iInter, Subtype.exists, Subtype.forall,
    exists_prop, mem_ofPred, ← eventually_atTop]
  constructor
  · rintro ⟨q,hq,he⟩
    exact hq.trans_le (ge_of_tendsto ha (he.mono fun _ hi => hi.le))
  · intro hx
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hx
    exact ⟨q,hq,ha.eventually (lt_mem_nhds hq')⟩

end Seeds
end OAI.NumberTheory.BSD.RADCOM.Trials.Decode
