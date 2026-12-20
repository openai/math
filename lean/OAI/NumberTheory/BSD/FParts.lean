module

public import Mathlib.Data.Finset.SDiff
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Defs

@[expose] public section
namespace OAI.NumberTheory.BSD

variable {α β ι κ : Type*}

structure FParts (s : ι → Finset α) (t : Finset α) : Prop where
  disj : Pairwise fun i j => Disjoint (s i) (s j)
  mem (x : α) : x ∈ t ↔ ∃ i, x ∈ s i

structure FParts₂ [DecidableEq α] (s r t : Finset α) : Prop where
  disj : Disjoint s r
  union : s ∪ r = t

namespace FParts

variable {s : ι → Finset α} {t t' : Finset α}

theorem sub (h : FParts s t) (i : ι) : s i ⊆ t :=
  fun _ hx => (h.mem _).mpr ⟨i, hx⟩

theorem unique (h : FParts s t) {i j : ι} {x : α}
    (hi : x ∈ s i) (hj : x ∈ s j) : i = j :=
  by_contra fun hij => Finset.disjoint_left.mp (h.disj hij) hi hj

theorem eq (h : FParts s t) (h' : FParts s t') : t = t' :=
  Finset.ext fun x => (h.mem x).trans (h'.mem x).symm

theorem disjoint_iff (h : FParts s t) :
    Disjoint t t' ↔ ∀ i, Disjoint (s i) t' := by
  refine ⟨fun h' i => Finset.disjoint_of_subset_left (h.sub i) h', ?_⟩
  intro H
  apply Finset.disjoint_left.mpr
  intro x hx
  obtain ⟨i, hi⟩ := (h.mem _).mp hx
  exact Finset.disjoint_left.mp (H i) hi

theorem of_pairwise [Fintype ι] [DecidableEq α]
    (h : Pairwise fun i j => Disjoint (s i) (s j)) :
    FParts s (Finset.univ.biUnion s) :=
  ⟨h, by simp⟩

theorem union [Fintype ι] [DecidableEq α] (h : FParts s t) :
    Finset.univ.biUnion s = t :=
  (of_pairwise h.disj).eq h

theorem reindex (h : FParts s t) (e : κ ≃ ι) :
    FParts (fun j => s (e j)) t where
  disj _ _ hij := h.disj (e.injective.ne hij)
  mem x := (h.mem x).trans e.symm.exists_congr_left

theorem flatten {κ : ι → Type*} {u : ∀ i, κ i → Finset α}
    (h : FParts s t) (g : ∀ i, FParts (u i) (s i)) :
    FParts (fun z : Sigma κ => u z.1 z.2) t where
  disj := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ ne
    by_cases e : i = i'
    · subst i'
      refine (g i).disj fun e' => ne ?_
      exact congrArg _ e'
    · exact (h.disj e).mono ((g i).sub j) ((g i').sub j')
  mem x := by simp [h.mem, fun i => (g i).mem]

theorem of_empty [IsEmpty ι] (s : ι → Finset α) : FParts s ∅ :=
  ⟨fun {i} => isEmptyElim i, by simp⟩

theorem of_subsingleton [Subsingleton ι] (s : ι → Finset α) (i : ι) :
    FParts s (s i) where
  disj _ _ ne := (ne (Subsingleton.elim _ _)).elim
  mem x := by
    refine ⟨fun hx => ⟨i, hx⟩, ?_⟩
    rintro ⟨j, hj⟩
    rwa [Subsingleton.elim i j]

theorem singletons (t : Finset α) : FParts (fun i : t => {i.val}) t where
  disj _ _ h := Finset.disjoint_singleton_left.mpr fun hh =>
    h (Subtype.ext (Finset.mem_singleton.mp hh))
  mem x := by simp

theorem image [DecidableEq β] (h : FParts s t) {f : α → β}
    (hf : Set.InjOn f t) :
    FParts (fun i => (s i).image f) (t.image f) where
  disj := by
    intro i j ne
    refine Finset.disjoint_left.mpr ?_
    intro y h1 h2
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨z, hz, e⟩ := Finset.mem_image.mp h2
    obtain rfl := hf (h.sub j hz) (h.sub i hx) e
    exact ne (h.unique hx hz)
  mem y := by
    constructor
    · intro h'
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h'
      obtain ⟨i, hi⟩ := (h.mem _).mp hx
      exact ⟨i, Finset.mem_image.mpr ⟨x, hi, rfl⟩⟩
    · rintro ⟨i, hi⟩
      exact Finset.image_subset_image (h.sub i) hi

end FParts

namespace FParts₂

variable [DecidableEq α] {s r t u v : Finset α}

theorem of_disjoint (h : Disjoint s r) : FParts₂ s r (s ∪ r) :=
  ⟨h, rfl⟩

theorem left (h : FParts₂ s r t) : s ⊆ t := h.union ▸ Finset.subset_union_left

theorem right (h : FParts₂ s r t) : r ⊆ t := h.union ▸ Finset.subset_union_right

theorem swap (h : FParts₂ s r t) : FParts₂ r s t :=
  ⟨h.disj.symm, (Finset.union_comm _ _).trans h.union⟩

theorem mem (h : FParts₂ s r t) (x : α) : x ∈ t ↔ x ∈ s ∨ x ∈ r := h.union ▸ Finset.mem_union

theorem empty_right (s : Finset α) : FParts₂ s ∅ s := ⟨by simp, by simp⟩

theorem sdiff (h : s ⊆ t) : FParts₂ s (t \ s) t :=
  ⟨Finset.disjoint_sdiff, Finset.union_sdiff_of_subset h⟩

theorem assoc (h : FParts₂ s r u) (h' : FParts₂ u t v) :
    FParts₂ r t (r ∪ t) ∧ FParts₂ s (r ∪ t) v :=
  ⟨of_disjoint (Finset.disjoint_of_subset_left h.right h'.disj),
    Finset.disjoint_union_right.mpr ⟨h.disj, Finset.disjoint_of_subset_left h.left h'.disj⟩,
    by rw [← Finset.union_assoc, h.union, h'.union]⟩

theorem bool_iff {s : Bool → Finset α} :
    FParts s t ↔ FParts₂ (s false) (s true) t := by
  constructor
  · intro h
    exact ⟨h.disj (by decide), Finset.ext fun x => by simp [h.mem]⟩
  · intro h
    refine ⟨?_, fun x => by simp [h.mem]⟩
    rintro (_|_) (_|_) ne
    · contradiction
    · exact h.disj
    · exact h.disj.symm
    · contradiction

theorem image [DecidableEq β] (h : FParts₂ s r t) {f : α → β}
    (hf : Set.InjOn f t) : FParts₂ (s.image f) (r.image f) (t.image f) := by
  have g : FParts (fun b : Bool => bif b then r else s) t := bool_iff.mpr h
  exact bool_iff.mp (g.image hf)

theorem sumElim {x : ι → Finset α} {y : κ → Finset α}
    (h : FParts₂ s r t) (hx : FParts x s) (hy : FParts y r) :
    FParts (Sum.elim x y) t where
  disj := by
    rintro (i|i) (j|j) ne
    · exact hx.disj fun hij => ne (congrArg _ hij)
    · exact h.disj.mono (hx.sub i) (hy.sub j)
    · exact h.disj.symm.mono (hy.sub i) (hx.sub j)
    · exact hy.disj fun hij => ne (congrArg _ hij)
  mem z := by simp [h.mem, hx.mem, hy.mem]

end FParts₂

end OAI.NumberTheory.BSD
