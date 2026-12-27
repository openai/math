module
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Rank

open Module MeasureTheory
open scoped Classical

variable {I V : Type} [AddCommGroup V] [Module ℚ V]

def options (s : Finset I) (v : I → V) : Finset (Finset I) :=
  s.powerset.filter fun t => LinearIndepOn ℚ v t

lemma mem_options {s t : Finset I} {v : I → V} :
    t ∈ options s v ↔ t ⊆ s ∧ LinearIndepOn ℚ v t := by simp [options]

lemma nonempty (s : Finset I) (v : I → V) : (options s v).Nonempty :=
  ⟨∅,by simp [mem_options]⟩

variable (s : Finset I) (v : I → V) (w : I → ℝ) (a : ℝ)

/-- Maximum weight of an independent set (positive excesses above a floor). -/
def bulk : ℝ := (options s v).sup' (nonempty ..) fun t => ∑ i ∈ t, max (w i - a) 0

/-- Strict superlevel span. -/
def active (r : ℝ) : Submodule ℚ V :=
  Submodule.span ℚ (v '' {i ∈ s | r < w i})

lemma active_le (r : ℝ) (S : Submodule ℚ V) :
    active s v w r ≤ S ↔ ∀ i ∈ s, r < w i → v i ∈ S := by
  rw [active, Submodule.span_le, Set.image_subset_iff]
  simp [Set.subset_def]

lemma mem_active {r : ℝ} {i : I} (hi : i ∈ s) (hw : r < w i) :
    v i ∈ active s v w r := (active_le ..).mp le_rfl i hi hw

lemma active_mono {t : Finset I} (h : t ⊆ s) (r : ℝ) :
    active t v w r ≤ active s v w r :=
  (active_le ..).mpr fun _ hi => mem_active _ _ _ (h hi)

lemma active_insert [DecidableEq I] (i : I) (r : ℝ) :
    active (insert i s) v w r =
      if r < w i then active s v w r ⊔ ℚ ∙ v i else active s v w r := by
  refine eq_of_forall_ge_iff fun S => ?_
  split <;> simp [active_le, *,and_comm]

lemma greedy :
    ∃ t ∈ options s v, active s v w = active t v w := by
  induction s using Finset.induction_on_min_value w with
  | empty => exact ⟨∅, by simp [mem_options], rfl⟩
  | insert i s _ hi ih =>
    obtain ⟨t,ht,e⟩ := ih
    obtain ⟨ts,ind⟩ := mem_options.mp ht
    by_cases h : v i ∈ Submodule.span ℚ (v '' (t : Set I))
    · refine ⟨t,mem_options.mpr ⟨ts.trans (Finset.subset_insert ..),ind⟩, funext fun r => ?_⟩
      rw [active_insert,e]
      split <;> [skip; rfl]
      next hr =>
        rw [sup_eq_left, Submodule.span_singleton_le_iff_mem]
        refine Submodule.span_mono (Set.image_mono ?_) h
        exact fun _ hj => ⟨hj,hr.trans_le (hi _ (ts hj))⟩
    refine ⟨insert i t,mem_options.mpr ⟨Finset.insert_subset_insert i ts,?_⟩,funext fun r => ?_⟩
    · rw [Finset.coe_insert]; exact ind.insert h
    rw [active_insert,active_insert,e]

/-- Rank above threshold (cut off below the floor). -/
def slice (r : ℝ) : ℝ := if a < r then finrank ℚ (active s v w r) else 0

lemma slice_ind (hs : LinearIndepOn ℚ v s) :
    slice s v w a = ∑ i ∈ s, (Set.Ioo a (w i)).indicator (fun _ => (1:ℝ)) := by
  funext r
  let t := s.filter fun i => r < w i
  have ht : LinearIndepOn ℚ v t := hs.mono (Finset.filter_subset ..)
  have ha : active s v w r = Submodule.span ℚ (Set.range fun i : t => v i) := by
    simp [active, t, Set.range, Set.image]
  by_cases hr : a < r
  · simp [slice, hr, Set.indicator]
    rw [ha]
    refine (finrank_span_eq_card ht).trans ?_
    simp [t]
  simp [slice, hr, Set.indicator]

lemma int_seg (x y : ℝ) :
    Integrable ((Set.Ioo x y).indicator (fun _ => (1:ℝ))) :=
  (integrable_indicator_iff measurableSet_Ioo).mpr
    (integrableOn_const (by simp))

lemma integral_seg (x y : ℝ) :
    ∫ r, (Set.Ioo x y).indicator (fun _ => (1:ℝ)) r = max (y-x) 0 := by
  simp [integral_indicator measurableSet_Ioo,Measure.real,ENNReal.toReal_ofReal']

lemma int_slice : Integrable (slice s v w a) := by
  obtain ⟨t,ht,e⟩ := greedy s v w
  have : slice s v w a = slice t v w a := by unfold slice; rw [e]
  rw [this, slice_ind _ _ _ _ (mem_options.mp ht).2]
  exact integrable_finsetSum' _ fun _ _ => int_seg ..

lemma integral_ind (hs : LinearIndepOn ℚ v s) :
    ∫ r, slice s v w a r = ∑ i ∈ s, max (w i - a) 0 := by
  rw [slice_ind _ _ _ _ hs]
  simp only [Finset.sum_apply]
  rw [integral_finsetSum _ (fun _ _ => int_seg ..)]
  simp only [integral_seg]

variable [FiniteDimensional ℚ V]

lemma bulk_eq : bulk s v w a = ∫ r, slice s v w a r := by
  refine le_antisymm (Finset.sup'_le _ _ fun t ht => ?_) ?_
  · obtain ⟨ts,ind⟩ := mem_options.mp ht
    rw [←integral_ind _ _ _ _ ind]
    refine integral_mono (int_slice ..) (int_slice ..) fun r => ?_
    unfold slice
    split
    · exact Nat.cast_le.mpr (Submodule.finrank_mono (active_mono _ _ _ ts _))
    · exact le_rfl
  obtain ⟨t,ht,e⟩ := greedy s v w
  have : slice s v w a = slice t v w a := by unfold slice; rw [e]
  rw [this, integral_ind _ _ _ _ (mem_options.mp ht).2]
  exact Finset.le_sup' (fun t => ∑ i ∈ t, max (w i - a) 0) ht

section
variable [DecidableEq I] (i : I)

lemma slice_sub (r : ℝ) :
    slice (insert i s) v w a r - slice s v w a r =
      if a < r ∧ r < w i ∧ v i ∉ active s v w r then 1 else 0 := by
  rw [slice, slice, active_insert]
  by_cases h : v i ∈ active s v w r
  · rw [sup_eq_left.mpr (Submodule.span_singleton_le_iff_mem .. |>.mpr h)]
    rw [ite_self]
    simp [h]
  by_cases hi : r < w i
  · rw [_root_.ite_eq_left hi, Submodule.finrank_sup_span_singleton h]
    split <;> simp_all
  rw [_root_.ite_eq_right hi]
  simp [hi]

lemma bulk_sub :
    bulk (insert i s) v w a - bulk s v w a =
      ∫ r, slice (insert i s) v w a r - slice s v w a r := by
  rw [bulk_eq,bulk_eq,integral_sub (int_slice ..) (int_slice ..)]

lemma le_bulk_insert : bulk s v w a ≤ bulk (insert i s) v w a := by
  rw [←sub_nonneg, bulk_sub]
  exact integral_nonneg fun r => by rw [slice_sub]; split <;> simp

open Filter Topology

/-- The inserted form is spanned at weight minus bulk increment
(including the floor, with full span there). -/
lemma read {b : ℝ} (hb : a < b)
    (hb' : b = w i - (bulk (insert i s) v w a - bulk s v w a)) :
    v i ∈ Submodule.span ℚ (v '' {j ∈ s | b ≤ w j}) := by
  by_contra h
  have : ∀ᶠ x in 𝓝 b, ∀ j ∈ s, x < w j → b ≤ w j := by
    rw [eventually_all_finset]
    intro j _
    rcases le_or_gt b (w j) with g|g
    · exact Eventually.of_forall fun _ _ => g
    filter_upwards [le_mem_nhds g] with _ hx he using (he.not_ge hx).elim
  obtain ⟨x,hx,ha,hb⟩ := ((this.filter_mono (nhdsWithin_le_nhds (s:=Set.Iio b))).and
    (Ioo_mem_nhdsLT hb)).exists
  have le : max (w i - x) 0 ≤ bulk (insert i s) v w a - bulk s v w a := by
    rw [bulk_sub, ←integral_seg]
    refine integral_mono (int_seg ..) ((int_slice ..).sub (int_slice ..)) fun r => ?_
    rw [slice_sub]
    by_cases hr : r ∈ Set.Ioo x (w i)
    · have g : v i ∉ active s v w r := by
        refine fun he => h (Submodule.span_mono (Set.image_mono ?_) he)
        exact fun j g => ⟨g.1,hx j g.1 (hr.1.trans g.2)⟩
      rw [_root_.ite_eq_left (show a < r ∧ _ from ⟨ha.trans hr.1,hr.2,g⟩), Set.indicator_of_mem hr]
    rw [Set.indicator_of_notMem hr]; split <;> norm_num
  linarith [le_max_left (w i - x) 0]

end

lemma bulk_le {b : ℝ} (hb : 0 ≤ b) (h : ∀ i ∈ s, w i - a ≤ b) :
    bulk s v w a ≤ finrank ℚ V * b := by
  refine Finset.sup'_le _ _ fun t ht => ?_
  obtain ⟨ts,ind⟩ := mem_options.mp ht
  have : t.card ≤ finrank ℚ V := by
    simpa using LinearIndependent.fintype_card_le_finrank ind
  refine (Finset.sum_le_card_nsmul _ _ b (fun i hi => max_le (h i (ts hi)) hb)).trans ?_
  rw [nsmul_eq_mul]
  gcongr

omit [FiniteDimensional ℚ V] in
lemma integrable {E : Type} [MeasurableSpace E] {μ : Measure E} {g : E → I → ℝ}
    (h : ∀ i ∈ s, Integrable (fun x => max (g x i - a) 0) μ) :
    Integrable (fun x => bulk s v (g x) a) μ := by
  have e : (fun x => bulk s v (g x) a) = (options s v).sup' (nonempty ..)
      (fun t x => ∑ i ∈ t, max (g x i - a) 0) := by ext; rw [Finset.sup'_apply]; rfl
  rw [e]
  exact Finset.sup'_induction (p:=fun f => Integrable f μ) _ _
    (fun _ hf _ hg => hf.sup hg)
    (fun _ ht => integrable_finsetSum _ fun i hi => h i ((mem_options.mp ht).1 hi))

lemma bulk_image {J : Type} [DecidableEq J] (f : I → J) (v : J → V) (w : J → ℝ) (a : ℝ) :
    bulk (s.image f) v w a = bulk s (fun i => v (f i)) (fun i => w (f i)) a := by
  have e : active (s.image f) v w = active s (fun i => v (f i)) (fun i => w (f i)) := by
    funext r
    apply eq_of_forall_ge_iff
    simp [active_le]
  rw [bulk_eq,bulk_eq]
  unfold slice; rw [e]

lemma bulk_empty : bulk ∅ v w a = 0 := by
  rw [bulk_eq]
  rw [integral_ind _ _ _ _ (by simp), Finset.sum_empty]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Rank
