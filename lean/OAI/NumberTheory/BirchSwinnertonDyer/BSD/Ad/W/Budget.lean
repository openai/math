module
public import Mathlib.MeasureTheory.Measure.Regular

/-!
# Saturating two budgets

Split a finite measure into two. Enough to assign two superadditive
budgets on compact sets, summing to at least the original budget
there, not overshooting globally. Extend by suprema.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W
open Set MeasureTheory
open scoped ENNReal

section
variable {S : Type*} [MeasurableSpace S]

/-- A superadditive budget on measurable sets. -/
structure Budget (p : Set S → ℝ≥0∞) : Prop where
  union : ∀ ⦃s t⦄, MeasurableSet s → MeasurableSet t → Disjoint s t → p s + p t ≤ p (s ∪ t)

namespace Budget
variable {p q : Set S → ℝ≥0∞}

lemma mono (h : Budget p) {s t} (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : s ⊆ t) :
    p s ≤ p t := by
  have hu := h.union hs (ht.diff hs) disjoint_sdiff_right
  rw [union_sdiff_cancel hst] at hu
  exact le_self_add.trans hu

lemma tsum_le (h : Budget p) {f : ℕ → Set S} (hf : ∀ n, MeasurableSet (f n))
    (hd : Pairwise (Function.onFun Disjoint f)) :
    ∑' n, p (f n) ≤ p (⋃ n, f n) := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => le_trans ?_
    (h.mono (s:=⋃ i ∈ s, f i) (.iUnion fun i => .iUnion fun _ => hf i)
      (.iUnion hf) (iUnion_mono fun _ => iUnion_subset fun _ => Subset.rfl))
  induction s using Finset.induction_on with
  | empty => simp
  | @insert n s hn ih =>
    rw [Finset.sum_insert hn,Finset.set_biUnion_insert]
    exact (add_le_add le_rfl ih).trans (h.union (hf _) (.iUnion fun _ => .iUnion fun _ => hf _)
      (disjoint_iUnion_right.mpr fun _ => disjoint_iUnion_right.mpr fun hi =>
        hd (by rintro rfl; contradiction)))

lemma realizes (h : Budget p) (k : Budget q)
    (μ : Measure S) [IsFiniteMeasure μ]
    (eq : ∀ s, MeasurableSet s → p s + q s = μ s) :
    ∃ ν : Measure S, ∀ s, MeasurableSet s → ν s = p s := by
  refine ⟨Measure.ofMeasurable (fun s _ => p s) ?_ ?_,Measure.ofMeasurable_apply⟩
  · exact nonpos_iff_eq_zero.mp (le_self_add.trans ((eq ∅ .empty).trans (measure_empty)).le)
  · intro f hf hd
    have m := MeasurableSet.iUnion hf
    have fin : q (⋃ n, f n) < ∞ :=
      le_add_self.trans_lt ((eq _ m).trans_lt (measure_lt_top ..))
    refine le_antisymm ((ENNReal.add_le_add_iff_right fin.ne).mp ?_) (h.tsum_le hf hd)
    rw [eq _ m, measure_iUnion hd hf]
    refine le_trans ?_ (add_le_add le_rfl (k.tsum_le hf hd))
    rw [← ENNReal.tsum_add]
    exact (tsum_congr fun i => (eq _ (hf i)).symm).le

lemma saturate (h : Budget p) (k : Budget q)
    (μ : Measure S) [IsFiniteMeasure μ]
    (ge : ∀ s, MeasurableSet s → μ s ≤ p s + q s)
    (le : p univ + q univ ≤ μ univ) :
    ∀ s, MeasurableSet s → p s + q s = μ s := by
  intro s hs
  refine le_antisymm ?_ (ge _ hs)
  refine (ENNReal.add_le_add_iff_right (measure_ne_top μ sᶜ)).mp ?_
  refine (add_le_add le_rfl (ge _ hs.compl)).trans ?_
  have hd := disjoint_compl_right (a := s)
  rw [add_add_add_comm, measure_add_measure_compl hs]
  refine (add_le_add (h.union hs hs.compl hd) (k.union hs hs.compl hd)).trans ?_
  rwa [union_compl_self]

end Budget
end

section
variable {S : Type*} [TopologicalSpace S]

def envelope (p : Set S → ℝ≥0∞) (s : Set S) : ℝ≥0∞ :=
  ⨆ K : {K : Set S // K ⊆ s ∧ IsCompact K}, p K

lemma le_envelope (p : Set S → ℝ≥0∞) {K s} (h : K ⊆ s) (hc : IsCompact K) :
    p K ≤ envelope p s :=
  le_iSup (fun K : {K : Set S // K ⊆ s ∧ IsCompact K} => p K) ⟨_,h,hc⟩

structure CompactBudget (p : Set S → ℝ≥0∞) : Prop where
  mono : ∀ ⦃K L⦄, IsCompact K → IsCompact L → K ⊆ L → p K ≤ p L
  union : ∀ ⦃K L⦄, IsCompact K → IsCompact L → Disjoint K L → p K + p L ≤ p (K ∪ L)

namespace CompactBudget
variable {p q : Set S → ℝ≥0∞}

lemma envelope_compact (h : CompactBudget p) {K} (hK : IsCompact K) :
    envelope p K = p K :=
  le_antisymm (iSup_le fun L => h.mono L.2.2 hK L.2.1) (le_envelope p Subset.rfl hK)

variable [MeasurableSpace S]

lemma budget (h : CompactBudget p) : Budget (envelope p) := by
  constructor
  intro s t _ _ hd
  have (s : Set S) : Nonempty {K : Set S // K ⊆ s ∧ IsCompact K} :=
    ⟨⟨_,empty_subset _,isCompact_empty⟩⟩
  rw [envelope,envelope,ENNReal.iSup_add]
  refine iSup_le fun K => ?_
  rw [ENNReal.add_iSup]
  refine iSup_le fun L => (h.union K.2.2 L.2.2 (hd.mono K.2.1 L.2.1)).trans
    (le_envelope p (union_subset_union K.2.1 L.2.1) (K.2.2.union L.2.2))

lemma saturated [CompactSpace S] (h : CompactBudget p) (k : CompactBudget q)
    (μ : Measure S) [IsFiniteMeasure μ] [Measure.InnerRegular μ]
    (ge : ∀ K, IsCompact K → μ K ≤ p K + q K)
    (le : p univ + q univ ≤ μ univ) :
    ∀ s, MeasurableSet s → envelope p s + envelope q s = μ s := by
  refine h.budget.saturate k.budget μ ?_
    (by rwa [h.envelope_compact isCompact_univ,k.envelope_compact isCompact_univ])
  intro s hs
  rw [hs.measure_eq_iSup_isCompact]
  exact iSup_le fun K => iSup_le fun hs => iSup_le fun hc =>
    (ge K hc).trans (add_le_add (le_envelope p hs hc) (le_envelope q hs hc))

end CompactBudget

end

section
open Filter
open scoped Topology
variable {S ι : Type*} [MeasurableSpace S]

/-- Pointwise ultralimit of measure amounts. -/
def amount (l : Ultrafilter ι) (m : ι → Measure S) (s : Set S) : ℝ≥0∞ :=
  (l.map (fun i => m i s)).lim

variable (l : Ultrafilter ι) (m : ι → Measure S)

lemma tendsto_amount (s) : Tendsto (fun i => m i s) l (𝓝 (amount l m s)) :=
  (l.map (fun i => m i s)).le_nhds_lim

lemma budget_amount : Budget (amount l m) :=
  ⟨fun {_ _} _ ht hd =>
    le_of_tendsto_of_tendsto' ((tendsto_amount ..).add (tendsto_amount ..))
      (tendsto_amount ..) fun _ => (measure_union hd ht).ge⟩

lemma amount_balance (n : ι → Measure S) (s) (a)
    (h : ∀ i, m i s + n i s = a) :
    amount l m s + amount l n s = a :=
  tendsto_nhds_unique ((tendsto_amount ..).add (tendsto_amount ..))
    (tendsto_const_nhds.congr fun i => (h i).symm)

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W
