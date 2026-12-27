module

public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.CompleteLattice.Finset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Order.Interval.Set.Basic


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P4

variable {ι : Type*} {I J : Finset ι} {i j : ι} {s t : Set (ι → ℝ)}

/-- Boolean combinations of conditions `x i - x j ≤ a` on times in `I`. -/
inductive IsSector (I : Finset ι) : Set (ι → ℝ) → Prop
  | le {i j : ι} (hi : i ∈ I) (hj : j ∈ I) (a : ℝ) : IsSector I {x | x i - x j ≤ a}
  | empty : IsSector I ∅
  | inter {s t : _} : IsSector I s → IsSector I t → IsSector I (s ∩ t)
  | compl {s : _} : IsSector I s → IsSector I sᶜ

namespace IsSector

lemma univ : IsSector I Set.univ := by
  simpa using (empty (I := I)).compl

lemma mono (hs : IsSector I s) (h : I ⊆ J) : IsSector J s := by
  induction hs with
  | le hi hj a => exact le (h hi) (h hj) a
  | empty => exact empty
  | inter _ _ ih kh => exact ih.inter kh
  | compl _ ih => exact ih.compl

lemma union (hs : IsSector I s) (ht : IsSector I t) : IsSector I (s ∪ t) := by
  simpa only [Set.compl_inter, compl_compl] using (hs.compl.inter ht.compl).compl

lemma sdiff (hs : IsSector I s) (ht : IsSector I t) : IsSector I (s \ t) :=
  hs.inter ht.compl

lemma ge (hi : i ∈ I) (hj : j ∈ I) (a : ℝ) :
    IsSector I {x | a ≤ x i - x j} := by
  simp_rw [show ∀ x : ι → ℝ, a ≤ x i - x j ↔ x j - x i ≤ -a from
    fun x => by rw [← neg_le_neg_iff, neg_sub]]
  exact le hj hi (-a)

lemma gt (hi : i ∈ I) (hj : j ∈ I) (a : ℝ) :
    IsSector I {x | a < x i - x j} := by
  simpa only [_root_.Set.compl_ofPred, not_le] using (le hi hj a).compl

lemma lt (hi : i ∈ I) (hj : j ∈ I) (a : ℝ) :
    IsSector I {x | x i - x j < a} := by
  simpa only [_root_.Set.compl_ofPred, not_le] using (ge hi hj a).compl

lemma Icc (hi : i ∈ I) (hj : j ∈ I) (a b : ℝ) :
    IsSector I {x | x i - x j ∈ Set.Icc a b} :=
  (ge hi hj a).inter (le hi hj b)

lemma Ico (hi : i ∈ I) (hj : j ∈ I) (a b : ℝ) :
    IsSector I {x | x i - x j ∈ Set.Ico a b} :=
  (ge hi hj a).inter (lt hi hj b)

lemma Ioc (hi : i ∈ I) (hj : j ∈ I) (a b : ℝ) :
    IsSector I {x | x i - x j ∈ Set.Ioc a b} :=
  (gt hi hj a).inter (le hi hj b)

lemma Ioo (hi : i ∈ I) (hj : j ∈ I) (a b : ℝ) :
    IsSector I {x | x i - x j ∈ Set.Ioo a b} :=
  (gt hi hj a).inter (lt hi hj b)

variable {α : Type*}

lemma biUnion {A : Finset α} {S : α → Set (ι → ℝ)}
    (h : ∀ a ∈ A, IsSector I (S a)) : IsSector I (⋃ a ∈ A, S a) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using (empty (I := I))
  | @insert a A _ ih =>
    rw [Finset.set_biUnion_insert]
    exact union (h _ (Finset.mem_insert_self ..))
      (ih fun _ hx => h _ (Finset.mem_insert_of_mem hx))

lemma iUnion [Fintype α] {S : α → Set (ι → ℝ)}
    (h : ∀ a, IsSector I (S a)) : IsSector I (⋃ a, S a) := by
  simpa using (biUnion (A := Finset.univ) (S := S) fun a _ => h a)

lemma biInter {A : Finset α} {S : α → Set (ι → ℝ)}
    (h : ∀ a ∈ A, IsSector I (S a)) : IsSector I (⋂ a ∈ A, S a) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using (univ (I := I))
  | @insert a A _ ih =>
    rw [Finset.set_biInter_insert]
    exact inter (h _ (Finset.mem_insert_self ..))
      (ih fun _ hx => h _ (Finset.mem_insert_of_mem hx))

lemma iInter [Fintype α] {S : α → Set (ι → ℝ)}
    (h : ∀ a, IsSector I (S a)) : IsSector I (⋂ a, S a) := by
  simpa using (biInter (A := Finset.univ) (S := S) fun a _ => h a)

lemma congr_mem (hs : IsSector I s) {x y : ι → ℝ}
    (h : ∀ i ∈ I, ∀ j ∈ I, x i - x j = y i - y j) : x ∈ s ↔ y ∈ s := by
  induction hs with
  | le hi hj _ => simp only [_root_.Set.mem_ofPred, h _ hi _ hj]
  | empty => simp
  | inter _ _ ih kh => exact and_congr ih kh
  | compl _ ih => exact not_congr ih

end IsSector

variable {C : Type*} [Category* C] [Preadditive C] {X : C}

/-- Action of sectors by idempotents, on possibly just a summand.
Values outside `IsSector` irrelevant. -/
structure PartialSectorProj (I : Finset ι) (X : C) where
  cut : Set (ι → ℝ) → (X ⟶ X)
  empty : cut ∅ = 0
  inter : ∀ {s t}, IsSector I s → IsSector I t → cut (s ∩ t) = cut s ≫ cut t
  compl : ∀ {s}, IsSector I s → cut sᶜ = cut Set.univ - cut s

/-- Unital action of sectors. -/
structure SectorProj (I : Finset ι) (X : C) extends PartialSectorProj I X where
  univ : cut Set.univ = 𝟙 X

namespace PartialSectorProj

variable (P : PartialSectorProj I X)

@[reassoc]
lemma idem (hs : IsSector I s) :
    P.cut s ≫ P.cut s = P.cut s := by
  rw [← P.inter hs hs, Set.inter_self]

@[reassoc]
lemma commute (hs : IsSector I s) (ht : IsSector I t) :
    P.cut s ≫ P.cut t = P.cut t ≫ P.cut s := by
  rw [← P.inter hs ht, ← P.inter ht hs, Set.inter_comm]

@[reassoc]
lemma comp_univ (hs : IsSector I s) :
    P.cut s ≫ P.cut Set.univ = P.cut s := by
  rw [← P.inter hs .univ, Set.inter_univ]

@[reassoc]
lemma univ_comp (hs : IsSector I s) :
    P.cut Set.univ ≫ P.cut s = P.cut s := by
  rw [← P.inter .univ hs, Set.univ_inter]


@[reassoc]
lemma comp_of_subset (hs : IsSector I s) (ht : IsSector I t) (h : s ⊆ t) :
    P.cut s ≫ P.cut t = P.cut s := by
  rw [← P.inter hs ht, Set.inter_eq_self_of_subset_left h]

@[reassoc]
lemma comp_of_superset (hs : IsSector I s) (ht : IsSector I t) (h : s ⊆ t) :
    P.cut t ≫ P.cut s = P.cut s := by
  rw [P.commute ht hs, P.comp_of_subset hs ht h]

@[reassoc]
lemma comp_of_disjoint (hs : IsSector I s) (ht : IsSector I t) (h : Disjoint s t) :
    P.cut s ≫ P.cut t = 0 := by
  rw [← P.inter hs ht, Set.disjoint_iff_inter_eq_empty.mp h, P.empty]

lemma split (hs : IsSector I s) (ht : IsSector I t) :
    P.cut (s ∩ t) + P.cut (s \ t) = P.cut s := by
  change _ + P.cut (s ∩ tᶜ) = _
  rw [P.inter hs ht, P.inter hs ht.compl, P.compl ht, Preadditive.comp_sub, P.comp_univ hs]
  exact add_sub_cancel _ _

lemma union (hs : IsSector I s) (ht : IsSector I t) (h : Disjoint s t) :
    P.cut (s ∪ t) = P.cut s + P.cut t := by
  have w := P.split (hs.union ht) hs
  rw [Set.union_inter_cancel_left, Set.union_sdiff_cancel_left
    (Set.disjoint_iff_inter_eq_empty.mp h).subset] at w
  exact w.symm


lemma biUnion {α : Type*} {A : Finset α} {S : α → Set (ι → ℝ)}
    (hs : ∀ a ∈ A, IsSector I (S a)) (h : (A : Set α).PairwiseDisjoint S) :
    P.cut (⋃ a ∈ A, S a) = ∑ a ∈ A, P.cut (S a) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using P.empty
  | @insert a A ha ih =>
    have ha' : a ∈ (insert a A : Finset α) := Finset.mem_insert_self ..
    have hs' : ∀ b ∈ A, IsSector I (S b) :=
      fun _ hb => hs _ (Finset.mem_insert_of_mem hb)
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha,
      P.union (hs a ha') (.biUnion hs'), ih hs']
    · exact h.subset (Finset.coe_subset.mpr (Finset.subset_insert ..))
    · simp only [Set.disjoint_iUnion_right]
      intro b hb
      exact h ha' (Finset.mem_insert_of_mem hb) (by rintro rfl; contradiction)

/-- Every sector disjoint from `u` acts as zero. -/
def SupportedOn (u : Set (ι → ℝ)) :=
  ∀ ⦃s⦄, IsSector I s → Disjoint s u → P.cut s = 0

variable {P} {u : Set (ι → ℝ)}


lemma SupportedOn.imp (hu : P.SupportedOn u) (hs : IsSector I s) (ht : IsSector I t)
    (h : ∀ x ∈ u, x ∈ s → x ∈ t) :
    P.cut s ≫ P.cut t = P.cut s := by
  have h₀ := P.split hs ht
  rw [hu (hs.sdiff ht) (Set.disjoint_left.mpr fun x hx hy => hx.2 (h x hy hx.1)),
    add_zero, P.inter hs ht] at h₀
  exact h₀

lemma SupportedOn.congr (hu : P.SupportedOn u) (hs : IsSector I s) (ht : IsSector I t)
    (h : ∀ x ∈ u, x ∈ s ↔ x ∈ t) :
    P.cut s = P.cut t := by
  rw [← hu.imp hs ht (fun x hx => (h x hx).1), P.commute hs ht]
  exact hu.imp ht hs (fun x hx => (h x hx).2)

lemma SupportedOn.cover (hu : P.SupportedOn u) (hs : IsSector I s) (h : u ⊆ s) :
    P.cut s = P.cut Set.univ :=
  hu.congr hs .univ (fun _ hx => iff_of_true (h hx) trivial)

variable (P)

lemma supportedOn_iff (hs : IsSector I s) :
    P.SupportedOn s ↔ P.cut s = P.cut Set.univ := by
  refine ⟨fun h => h.cover hs (Set.Subset.refl _), ?_⟩
  intro h t ht hd
  have k := P.comp_of_disjoint ht hs hd
  rwa [h, P.comp_univ ht] at k

end PartialSectorProj

end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
