module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Max

/-!
# Ordered prefixes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake

variable {ι : Type*} [LinearOrder ι] {K L M : Finset ι} {i j k : ι} {n m : ℕ}

/-- Earlier vertices of `K`. -/
def before (K : Finset ι) (i : ι) := {x ∈ K | x < i}

/-- Zero-based index in K. -/
def idx (K : Finset ι) (i : ι) : ℕ := (before K i).card

/-- The first (at most) n vertices of K. -/
def prefn (K : Finset ι) (n : ℕ) : Finset ι := {i ∈ K | idx K i < n}

/-- Lists are separated. -/
def Ahead (K L : Finset ι) := ∀ ⦃i j⦄, i ∈ K → j ∈ L → i < j

@[simp] lemma mem_before : j ∈ before K i ↔ j ∈ K ∧ j < i := Finset.mem_filter

lemma before_subset (K : Finset ι) (i : ι) : before K i ⊆ K := Finset.filter_subset ..

@[simp] lemma notMem_before : i ∉ before K i := by simp

lemma before_mono (h : i ≤ j) : before K i ⊆ before K j :=
  fun _ hx => mem_before.mpr ⟨(mem_before.mp hx).1,(mem_before.mp hx).2.trans_le h⟩

lemma idx_le_card (K : Finset ι) (i : ι) : idx K i ≤ K.card :=
  Finset.card_le_card (before_subset ..)

lemma idx_lt_card (hi : i ∈ K) : idx K i < K.card :=
  Finset.card_lt_card ⟨before_subset .., fun h => notMem_before (h hi)⟩

lemma idx_mono (K : Finset ι) : Monotone (idx K) := fun _ _ h =>
  Finset.card_le_card (before_mono h)

lemma idx_strict (hi : i ∈ K) (lt : i < j) : idx K i < idx K j :=
  Finset.card_lt_card ⟨before_mono lt.le, fun h => notMem_before (h (mem_before.mpr ⟨hi,lt⟩))⟩

lemma idx_lt_iff (hi : i ∈ K) : idx K i < idx K j ↔ i < j :=
  ⟨(idx_mono K).reflect_lt, idx_strict hi⟩

lemma idx_le_iff (hj : j ∈ K) : idx K i ≤ idx K j ↔ i ≤ j :=
  not_lt.symm.trans ((idx_lt_iff hj).not.trans not_lt)

lemma idx_eq_iff (hi : i ∈ K) (hj : j ∈ K) : idx K i = idx K j ↔ i = j := by
  rw [le_antisymm_iff, idx_le_iff hj, idx_le_iff hi, ← le_antisymm_iff]

lemma idx_surj (K : Finset ι) (h : n < K.card) : ∃ i ∈ K, idx K i = n := by
  have hIm : K.image (idx K) = Finset.range K.card := by
    apply Finset.eq_of_subset_of_card_le
    · intro _ hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (idx_lt_card hi)
    · rw [Finset.card_range, Finset.card_image_iff.mpr]
      intro i hi j hj eq
      exact (idx_eq_iff hi hj).mp eq
  exact Finset.mem_image.mp (hIm.symm ▸ Finset.mem_range.mpr h)

@[simp] lemma mem_prefn : i ∈ prefn K n ↔ i ∈ K ∧ idx K i < n := Finset.mem_filter

lemma prefn_subset (K : Finset ι) (n : ℕ) : prefn K n ⊆ K := Finset.filter_subset ..

lemma prefn_mono (K : Finset ι) (h : n ≤ m) : prefn K n ⊆ prefn K m :=
  fun _ hi => mem_prefn.mpr ⟨(mem_prefn.mp hi).1,(mem_prefn.mp hi).2.trans_le h⟩

@[simp] lemma prefn_zero (K : Finset ι) : prefn K 0 = ∅ := by ext; simp

lemma prefn_full (h : K.card ≤ n) : prefn K n = K :=
  Finset.Subset.antisymm (prefn_subset ..) fun _ hi =>
    mem_prefn.mpr ⟨hi,(idx_lt_card hi).trans_le h⟩

@[simp] lemma prefn_card (K : Finset ι) : prefn K K.card = K := prefn_full le_rfl

@[simp] lemma prefn_idx (K : Finset ι) (i : ι) : prefn K (idx K i) = before K i := by
  ext j
  by_cases hj : j ∈ K
  · simp [hj,idx_lt_iff hj]
  · simp [hj]

lemma prefn_idx_succ (hi : i ∈ K) :
    prefn K (idx K i + 1) = insert i (before K i) := by
  ext j
  rw [mem_prefn, Nat.lt_succ_iff, idx_le_iff hi, Finset.mem_insert, mem_before]
  rcases lt_trichotomy j i with h|rfl|h
  · simp [h, h.le, h.ne]
  · simp [hi]
  · simp [h.ne',not_lt_of_gt h,not_le_of_gt h]

lemma before_prefn (h : idx K i ≤ n) :
    before (prefn K n) i = before K i := by
  ext j
  rw [mem_before, mem_before, mem_prefn]
  exact ⟨fun ⟨⟨hj,_⟩,lt⟩ => ⟨hj,lt⟩, fun ⟨hj,lt⟩ => ⟨⟨hj,(idx_strict hj lt).trans_le h⟩,lt⟩⟩

lemma idx_prefn_of_mem (h : i ∈ prefn K n) : idx (prefn K n) i = idx K i :=
  congrArg _ (before_prefn (mem_prefn.mp h).2.le)

@[simp] lemma prefn_prefn (K : Finset ι) (m n : ℕ) :
    prefn (prefn K m) n = prefn K (min m n) := by
  ext i
  rw [mem_prefn, mem_prefn (K:=K) (n:=min m n), lt_min_iff, ← and_assoc,
    ← mem_prefn (K := K)]
  by_cases hi : i ∈ prefn K m
  · rw [idx_prefn_of_mem hi]
  · simp only [hi, false_and]

@[simp] lemma card_prefn (K : Finset ι) (n : ℕ) :
    (prefn K n).card = min n K.card := by
  rcases le_or_gt K.card n with h|h
  · rw [prefn_full h, min_eq_right h]
  obtain ⟨i,_,rfl⟩ := idx_surj K h
  rw [prefn_idx, min_eq_left h.le]
  rfl

namespace Ahead

lemma trans (p : Ahead K L) (q : Ahead L M) (h : L.Nonempty) : Ahead K M := by
  obtain ⟨i,hi⟩ := h
  exact fun _ _ hx hy => (p hx hi).trans (q hi hy)

lemma disjoint (p : Ahead K L) : Disjoint K L :=
  Finset.disjoint_left.mpr fun i hi hj => lt_irrefl i (p hi hj)

lemma union_left (p : Ahead K M) (q : Ahead L M) : Ahead (K ∪ L) M :=
  fun _ _ hi hj => (Finset.mem_union.mp hi).elim (fun h => p h hj) (fun h => q h hj)

lemma union_right (p : Ahead K L) (q : Ahead K M) : Ahead K (L ∪ M) :=
  fun _ _ hi hj => (Finset.mem_union.mp hj).elim (p hi) (q hi)

lemma before_left (p : Ahead K L) (hi : i ∈ K) :
    before (K ∪ L) i = before K i := by
  ext j
  rw [mem_before, mem_before, Finset.mem_union]
  by_cases hj : j ∈ L
  · simp [not_lt_of_gt (p hi hj)]
  · simp [hj]

lemma before_right (p : Ahead K L) (hi : i ∈ L) :
    before (K ∪ L) i = K ∪ before L i := by
  ext j
  rw [mem_before, Finset.mem_union, Finset.mem_union, mem_before]
  by_cases hj : j ∈ K
  · simp [hj, p hj hi]
  · simp [hj]

lemma idx_left (p : Ahead K L) (hi : i ∈ K) :
    idx (K ∪ L) i = idx K i := congrArg _ (p.before_left hi)

lemma idx_right (p : Ahead K L) (hi : i ∈ L) :
    idx (K ∪ L) i = K.card + idx L i := by
  unfold idx
  rw [p.before_right hi, Finset.card_union_of_disjoint]
  exact p.disjoint.mono_right (before_subset ..)

end Ahead
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake
