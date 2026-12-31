module

public import OAI.NumberTheory.Langlands.BandBasic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Grids and bounds

A compact step function has finite range and is locally constant on the right.
For finite-label profiles this gives a bound `x.peak`; for bands it shows the
hull is again half-open.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {α β G ι : Type*} {z : α} {f : ℝ → α} {C D : Finset ℝ} {s t : ℝ}

namespace IsGrid

lemma mono (h : IsGrid C f) (hCD : C ⊆ D) : IsGrid D f :=
  fun _ _ h' => h (fun _ hc => h' _ (hCD hc))

lemma map (h : IsGrid C f) (g : α → β) : IsGrid C (fun s => g (f s)) :=
  fun _ _ hs => congrArg g (h hs)

lemma cross (h : IsGrid C f) (hst : s ≤ t) (hne : f s ≠ f t) :
    ∃ c ∈ C, s < c ∧ c ≤ t ∧ ∀ u ∈ Set.Icc c t, f u = f t := by
  have hbad : ¬ (∀ c ∈ C, c ≤ t → c ≤ s) :=
    fun hall => hne (h (fun c hc => ⟨fun h' => h'.trans hst, hall c hc⟩))
  push Not at hbad
  obtain ⟨a, ha, hat, hsa⟩ := hbad
  let D := C.filter (· ≤ t)
  have haD : a ∈ D := Finset.mem_filter.mpr ⟨ha, hat⟩
  obtain ⟨c, hc, hcmax⟩ := Finset.exists_max_image D (fun x => x) ⟨a, haD⟩
  obtain ⟨hcC, hct⟩ := Finset.mem_filter.mp hc
  refine ⟨c, hcC, hsa.trans_le (hcmax a haD), hct, ?_⟩
  rintro u ⟨hcu, hut⟩
  apply h
  intro b hb
  exact ⟨fun hbu => hbu.trans hut,
    fun hbt => (hcmax b (Finset.mem_filter.mpr ⟨hb, hbt⟩)).trans hcu⟩

lemma exists_right (h : IsGrid C f) (s : ℝ) :
    ∃ t > s, ∀ u ∈ Set.Ico s t, f u = f s := by
  let D := (insert (s + 1) C).filter (s < ·)
  have hne : D.Nonempty := ⟨s + 1, by simp [D]⟩
  obtain ⟨t, ht, htmin⟩ := Finset.exists_min_image D (fun x => x) hne
  refine ⟨t, (Finset.mem_filter.mp ht).2, ?_⟩
  rintro u ⟨hsu, hut⟩
  by_contra hne
  obtain ⟨c, hc, hsc, hcu, _⟩ := h.cross hsu (Ne.symm hne)
  have : t ≤ c := htmin c (by simp [D, hc, hsc])
  exact hut.not_ge (this.trans hcu)

end IsGrid

namespace CompactStep

lemma exists_left_eq (hf : CompactStep z f) (s : ℝ) : ∃ t < s, f t = z := by
  obtain ⟨a, ha⟩ := hf.left
  obtain ⟨t, ht⟩ := exists_lt (min a s)
  exact ⟨t, (lt_min_iff.mp ht).2, ha t (lt_min_iff.mp ht).1⟩

lemma exists_right_eq (hf : CompactStep z f) (s : ℝ) : ∃ t > s, f t = z := by
  obtain ⟨a, ha⟩ := hf.right
  obtain ⟨t, ht⟩ := exists_gt (max a s)
  exact ⟨t, (max_lt_iff.mp ht).2, ha t (max_lt_iff.mp ht).1.le⟩

lemma finite_range (hf : CompactStep z f) : (Set.range f).Finite := by
  obtain ⟨C, hC⟩ := hf.exists_grid
  apply ((C.finite_toSet.image f).insert z).subset
  rintro _ ⟨t, rfl⟩
  rw [Set.mem_insert_iff]
  refine or_iff_not_imp_left.mpr (fun ht => ?_)
  obtain ⟨s, hst, hs⟩ := hf.exists_left_eq t
  obtain ⟨c, hc, -, hct, h⟩ := hC.cross hst.le (by rwa [hs, ne_comm])
  exact ⟨c, hc, h c ⟨le_rfl, hct⟩⟩

lemma exists_right (hf : CompactStep z f) (s : ℝ) :
    ∃ t > s, ∀ u ∈ Set.Ico s t, f u = f s := by
  obtain ⟨_, hC⟩ := hf.exists_grid
  exact hC.exists_right s

lemma sum [AddCommMonoid α] (S : Finset ι) (f : ι → ℝ → α) (hf : ∀ i ∈ S, CompactStep 0 (f i)) :
    CompactStep 0 (fun s => ∑ i ∈ S, f i s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using CompactStep.const (0 : α)
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at hf
    exact hf.1.map₂ (ih hf.2) (· + ·) (zero_add _)

end CompactStep

namespace Band

variable {J K : Band G} {a b : ℝ}

lemma compactStep_fiber (J : Band G) (g : G) :
    CompactStep False (fun s => (s, g) ∈ J) :=
  J.compactStep.map (· g) rfl

lemma slopes_nonempty (h : J ≠ ⊥) : J.slopes.Nonempty :=
  exists_mem h

lemma bddBelow_slopes (J : Band G) : BddBelow J.slopes := by
  obtain ⟨a, ha⟩ := J.compactStep.left
  refine ⟨a, ?_⟩
  rintro s ⟨g, hg⟩
  by_contra! h
  exact Eq.mp (congrFun (ha s h) g) hg

lemma bddAbove_slopes (J : Band G) : BddAbove J.slopes := by
  obtain ⟨a, ha⟩ := J.compactStep.right
  refine ⟨a, ?_⟩
  rintro s ⟨g, hg⟩
  by_contra! h
  exact Eq.mp (congrFun (ha s h.le) g) hg

lemma le_hull (J : Band G) : J ≤ Ico J.left J.right := by
  rw [le_iff]
  intro s g h
  obtain ⟨t, hst, ht⟩ := (J.compactStep_fiber g).exists_right s
  obtain ⟨u, hsu, hut⟩ := exists_between hst
  exact ⟨csInf_le J.bddBelow_slopes ⟨g, h⟩,
    hsu.trans_le (le_csSup J.bddAbove_slopes ⟨g, (ht u ⟨hsu.le, hut⟩).mpr h⟩)⟩

lemma le_left (hne : J ≠ ⊥) (h : J ≤ Ico a b) : a ≤ J.left :=
  le_csInf (slopes_nonempty hne) (by rintro s ⟨g, hg⟩; exact (h hg).1)

lemma right_le (hne : J ≠ ⊥) (h : J ≤ Ico a b) : J.right ≤ b :=
  csSup_le (slopes_nonempty hne) (by rintro s ⟨g, hg⟩; exact (h hg).2.le)

lemma left_lt_right (h : J ≠ ⊥) : J.left < J.right := by
  obtain ⟨s, g, hg⟩ := exists_mem h
  exact lt_of_le_of_lt (J.le_hull hg).1 (J.le_hull hg).2

lemma span_pos (h : J ≠ ⊥) : 0 < J.span := sub_pos.mpr (left_lt_right h)

@[simp] lemma slopes_bot : (⊥ : Band G).slopes = ∅ := by ext; simp
@[simp] lemma left_bot : (⊥ : Band G).left = 0 := by simp [left]
@[simp] lemma right_bot : (⊥ : Band G).right = 0 := by simp [right]
@[simp] lemma span_bot : (⊥ : Band G).span = 0 := by simp [span]

lemma span_nonneg (J : Band G) : 0 ≤ J.span := by
  by_cases h : J = ⊥
  · simp [h]
  · exact (span_pos h).le

lemma span_mono (h : J ≤ K) : J.span ≤ K.span := by
  by_cases hj : J = ⊥
  · simpa [hj] using K.span_nonneg
  · have h' := h.trans K.le_hull
    exact sub_le_sub (right_le hj h') (le_left hj h')

lemma left_mem_slopes (hne : J ≠ ⊥) : J.left ∈ J.slopes := by
  obtain ⟨t, hlt, h⟩ := J.compactStep.exists_right J.left
  obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt (slopes_nonempty hne) hlt
  obtain ⟨g, hg⟩ := hs
  exact ⟨g, (congrFun (h s ⟨(J.le_hull hg).1,hst⟩) g).mp hg⟩

@[simp] lemma slopes_Ico [Nonempty G] (a b) : (Ico a b : Band G).slopes = Set.Ico a b := by
  ext
  simp

@[simp] lemma slopes_one (g : G) (a b) : (one g a b).slopes = Set.Ico a b := by ext; simp

lemma left_Ico [Nonempty G] (h : a < b) : (Ico a b : Band G).left = a := by simp [left, h]
lemma right_Ico [Nonempty G] (h : a < b) : (Ico a b : Band G).right = b := by simp [right, h]
lemma left_one (g : G) (h : a < b) : (one g a b).left = a := by simp [left, h]
lemma right_one (g : G) (h : a < b) : (one g a b).right = b := by simp [right, h]

end Band

namespace StepProfile

variable {x y : StepProfile G}

lemma compactStep_eval (x : StepProfile G) (g : G) :
    CompactStep 0 (fun s => x s g) :=
  x.compactStep.map (· g) rfl

lemma peak_le (h : ∀ s g, x s g ≤ t) (ht : 0 ≤ t) : x.peak ≤ t :=
  Real.iSup_le (fun _ => h _ _) ht

lemma peak_nonneg (x : StepProfile G) : 0 ≤ x.peak :=
  Real.iSup_nonneg (fun _ => x.nonneg ..)

@[simp] lemma peak_zero : (0 : StepProfile G).peak = 0 :=
  (peak_le (fun _ _ => le_rfl) le_rfl).antisymm (peak_nonneg _)

variable [Finite G]

lemma finite_range (x : StepProfile G) :
    (Set.range (fun p : ℝ × G => x p.1 p.2)).Finite := by
  apply (Set.finite_iUnion (fun g => (x.compactStep_eval g).finite_range)).subset
  rintro _ ⟨⟨s,g⟩, rfl⟩
  exact Set.mem_iUnion.mpr ⟨g, s, rfl⟩

lemma le_peak (x : StepProfile G) (s g) : x s g ≤ x.peak :=
  le_csSup x.finite_range.bddAbove ⟨(s,g), rfl⟩

lemma peak_mono (h : x ≤ y) : x.peak ≤ y.peak :=
  peak_le (fun _ _ => le_trans (h _ _) (y.le_peak ..)) y.peak_nonneg

lemma peak_sup (x y : StepProfile G) : (x ⊔ y).peak = max x.peak y.peak :=
  le_antisymm
    (peak_le (fun s g => max_le_max (x.le_peak s g) (y.le_peak ..))
      (x.peak_nonneg.trans (le_max_left ..)))
    (max_le (peak_mono le_sup_left) (peak_mono le_sup_right))

lemma exists_eq_peak [Nonempty G] (x : StepProfile G) : ∃ s g, x s g = x.peak := by
  obtain ⟨⟨s,g⟩, h⟩ := (Set.range_nonempty _).csSup_mem x.finite_range
  exact ⟨s, g, h⟩

lemma le_profile (x : StepProfile G) : x ≤ x.support.profile x.peak := by
  rw [le_iff]
  intro s g
  by_cases h : x s g = 0
  · rw [h]
    exact nonneg ..
  · simpa [h, x.peak_nonneg] using x.le_peak s g

end StepProfile
end OAI.NumberTheory.Langlands
