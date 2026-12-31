module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Sigma.Order

/-!
# Blocks

`Blocks n ι` describes a partition of `Fin n` into consecutive blocks, some
possibly empty. We allow arbitrary finite linearly ordered index types so that
refinements have definitionally the expected sizes at reducible transparency.

The main accessors are `s.coord i x : Fin n` for `x : Fin (s.size i)` and
`s.idx : Fin n → ι`. To write `a : Fin n` as `s.coord i x`, use
`obtain ⟨i,x,rfl⟩ := s.exists_coord a`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

/-- Partition into consecutive blocks (allowing empty blocks). -/
@[ext]
structure Blocks (n : ℕ) (ι : Type) [Fintype ι] [LinearOrder ι] where
  size : ι → ℕ
  total : ∑ i, size i = n

namespace Blocks

variable {n : ℕ} {ι : Type}

section Coordinate

variable [Fintype ι] [LinearOrder ι] (s : Blocks n ι)

lemma size_le (i : ι) : s.size i ≤ n :=
  (Finset.single_le_sum (f := s.size) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq
    s.total

/-- Offset of block `i`. -/
def offset (i : ι) : ℕ := ∑ j, if j < i then s.size j else 0

lemma offset_add_size (i : ι) :
    s.offset i + s.size i = ∑ j, if j ≤ i then s.size j else 0 := by
  have : s.size i = ∑ j, if j = i then s.size j else 0 := by simp
  rw [this, offset, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy j i with h | rfl | h
  · simp [h, h.ne, h.le]
  · simp
  · simp [h.not_gt, h.ne', h.not_ge]

lemma offset_add_size_le (i : ι) : s.offset i + s.size i ≤ n := by
  rw [offset_add_size]
  refine le_trans (Finset.sum_le_sum ?_) (le_of_eq s.total)
  intro j _
  split
  · exact le_rfl
  · exact Nat.zero_le _

lemma offset_add_size_le_offset {i j : ι} (h : i < j) :
    s.offset i + s.size i ≤ s.offset j := by
  rw [offset_add_size]
  refine Finset.sum_le_sum fun k _ => ?_
  split
  · rename_i hk; rw [ite_eq_left (lt_of_le_of_lt hk h)]
  · exact Nat.zero_le _

/-- Coordinate of local index `x` from block `i`. -/
def coord (i : ι) (x : Fin (s.size i)) : Fin n :=
  ⟨s.offset i + x, (Nat.add_lt_add_left x.isLt _).trans_le (s.offset_add_size_le i)⟩

lemma val_coord (i : ι) (x : Fin (s.size i)) :
    (s.coord i x).val = s.offset i + x := rfl

lemma strictMono_coord (i : ι) : StrictMono (s.coord i) :=
  fun _ _ h => Nat.add_lt_add_left h _

lemma coord_injective (i : ι) : Function.Injective (s.coord i) :=
  (s.strictMono_coord i).injective

@[simp]
lemma coord_inj {i : ι} {x y : Fin (s.size i)} :
    s.coord i x = s.coord i y ↔ x = y :=
  (s.coord_injective i).eq_iff

@[simp]
lemma coord_lt_coord {i : ι} {x y : Fin (s.size i)} :
    s.coord i x < s.coord i y ↔ x < y :=
  (s.strictMono_coord i).lt_iff_lt

@[simp]
lemma coord_le_coord {i : ι} {x y : Fin (s.size i)} :
    s.coord i x ≤ s.coord i y ↔ x ≤ y :=
  (s.strictMono_coord i).le_iff_le

lemma coord_lt_coord_of_lt {i j : ι} (h : i < j) (x : Fin (s.size i)) (y : Fin (s.size j)) :
    s.coord i x < s.coord j y :=
  show s.offset i + x < s.offset j + y from
    (Nat.add_lt_add_left x.isLt _).trans_le ((s.offset_add_size_le_offset h).trans
      (Nat.le_add_right _ _))

lemma coord_ne_of_ne {i j : ι} (h : i ≠ j) (x : Fin (s.size i)) (y : Fin (s.size j)) :
    s.coord i x ≠ s.coord j y := by
  rcases lt_or_gt_of_ne h with h | h
  · exact (s.coord_lt_coord_of_lt h x y).ne
  · exact (s.coord_lt_coord_of_lt h y x).ne'

/-- The coordinates enumerate `Fin n` bijectively. -/
def equiv : (Σ i, Fin (s.size i)) ≃ Fin n :=
  Equiv.ofBijective (fun z => s.coord z.1 z.2) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp [Fintype.card_sigma, s.total]⟩
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    obtain rfl : i = j := by_contradiction fun hij => s.coord_ne_of_ne hij x y h
    obtain rfl := s.coord_injective i h
    rfl)

lemma equiv_apply (z : Σ i, Fin (s.size i)) :
    s.equiv z = s.coord z.1 z.2 := rfl

@[simp]
lemma equiv_symm_coord (i : ι) (x : Fin (s.size i)) :
    s.equiv.symm (s.coord i x) = ⟨i,x⟩ :=
  s.equiv.symm_apply_apply ⟨i,x⟩

lemma exists_coord (a : Fin n) : ∃ i x, s.coord i x = a :=
  ⟨_, _, s.equiv.apply_symm_apply a⟩

@[to_additive]
lemma prod_coord {M : Type*} [CommMonoid M] (f : Fin n → M) :
    ∏ a, f a = ∏ i, ∏ x, f (s.coord i x) := by
  rw [← s.equiv.prod_comp f, Fintype.prod_sigma]
  rfl

/-- Block index. -/
def idx (a : Fin n) : ι := (s.equiv.symm a).1

@[simp]
lemma idx_coord (i : ι) (x : Fin (s.size i)) :
    s.idx (s.coord i x) = i := by rw [idx, equiv_symm_coord]

lemma idx_eq_iff (a : Fin n) (i : ι) :
    s.idx a = i ↔ ∃ x, s.coord i x = a := by
  constructor
  · rintro rfl
    exact ⟨_, s.equiv.apply_symm_apply a⟩
  · rintro ⟨x,rfl⟩
    exact s.idx_coord ..

lemma monotone_idx : Monotone s.idx := by
  intro a b h
  obtain ⟨i,x,rfl⟩ := s.exists_coord a
  obtain ⟨j,y,rfl⟩ := s.exists_coord b
  rw [idx_coord, idx_coord]
  exact le_of_not_gt fun h' => (s.coord_lt_coord_of_lt h' y x).not_ge h

lemma coord_unique (f : ∀ i, Fin (s.size i) → Fin n)
    (hi : ∀ i, StrictMono (f i)) (hij : ∀ i j, i < j → ∀ x y, f i x < f j y)
    (i : ι) (x : Fin (s.size i)) : s.coord i x = f i x := by
  let g (a : Fin n) := f (s.equiv.symm a).1 (s.equiv.symm a).2
  have hg (k : ι) (z : Fin (s.size k)) : g (s.coord k z) = f k z := by
    unfold g
    rw [equiv_symm_coord]
  have hm : StrictMono g := by
    intro a b hab
    obtain ⟨k,z,rfl⟩ := s.exists_coord a
    obtain ⟨l,w,rfl⟩ := s.exists_coord b
    rw [hg, hg]
    rcases lt_trichotomy k l with h | rfl | h
    · exact hij k l h z w
    · exact hi k (s.coord_lt_coord.mp hab)
    · exact (hab.not_gt <| s.coord_lt_coord_of_lt h w z).elim
  rw [← hg]
  exact le_antisymm (hm.id_le _) (hm.le_id _)

end Coordinate

/-- Singleton blocks. -/
abbrev ones (n : ℕ) : Blocks n (Fin n) where
  size _ := 1
  total := by simp

lemma size_ones (i : Fin n) : (ones n).size i = 1 := rfl

@[simp]
lemma coord_ones (i : Fin n) (x : Fin 1) :
    (ones n).coord i x = i :=
  (ones n).coord_unique (fun j _ => j)
    (fun _ _ _ h => (h.ne (Subsingleton.elim _ _)).elim)
    (fun _ _ h _ _ => h) i x

@[simp]
lemma idx_ones (i : Fin n) : (ones n).idx i = i := by
  simpa only [coord_ones] using (ones n).idx_coord i (0 : Fin 1)

/-- A pair of blocks. The `false` block comes first. -/
abbrev bin (a b : ℕ) {n : ℕ} (h : a + b = n) : Blocks n Bool where
  size := @Bool.rec (fun _ => ℕ) a b
  total := by rw [Fintype.sum_bool, add_comm]; exact h

section Binary

variable {a b : ℕ} (h : a + b = n)

lemma size_bin_false : (bin a b h).size false = a := rfl
lemma size_bin_true : (bin a b h).size true = b := rfl

lemma offset_bin_false : (bin a b h).offset false = 0 := by
  simp [offset]

lemma offset_bin_true : (bin a b h).offset true = a := by
  simp [offset]

lemma val_coord_bin_false (i : Fin a) :
    ((bin a b h).coord false i).val = i := by
  rw [val_coord, offset_bin_false, zero_add]

lemma val_coord_bin_true (i : Fin b) :
    ((bin a b h).coord true i).val = a + i := by
  rw [val_coord, offset_bin_true]

lemma coord_bin_false (i : Fin a) :
    (bin a b h).coord false i = Fin.cast h (i.castAdd b) :=
  Fin.ext (val_coord_bin_false h i)

lemma coord_bin_true (i : Fin b) :
    (bin a b h).coord true i = Fin.cast h (Fin.natAdd a i) :=
  Fin.ext (val_coord_bin_true h i)

lemma idx_bin_eq_false (i : Fin n) :
    (bin a b h).idx i = false ↔ i.val < a := by
  obtain ⟨k,x,rfl⟩ := (bin a b h).exists_coord i
  rw [idx_coord]
  cases k
  · rw [val_coord_bin_false]
    exact iff_of_true rfl x.isLt
  · rw [val_coord_bin_true]
    simp

lemma idx_bin_eq_true (i : Fin n) :
    (bin a b h).idx i = true ↔ a ≤ i.val := by
  simpa using not_congr (idx_bin_eq_false h i)

end Binary

/-- Indices for a refinement (lexicographic sigma, with dedicated projections to ease
definitional equality of sizes). -/
structure RefIdx (κ : ι → Type) where
  fst : ι
  snd : κ fst

namespace RefIdx

variable {κ : ι → Type}

/-- The underlying sigma. -/
def equiv : RefIdx κ ≃ (Σ i, κ i) where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

section
variable [Fintype ι] [∀ i, Fintype (κ i)]

instance : Fintype (RefIdx κ) :=
  Fintype.ofEquiv _ equiv.symm

@[to_additive]
lemma prod_eq {M : Type*} [CommMonoid M] (f : RefIdx κ → M) :
    ∏ x, f x = ∏ i, ∏ j, f ⟨i,j⟩ := by
  rw [← equiv.symm.prod_comp f, Fintype.prod_sigma]
  rfl
end

variable [LinearOrder ι] [∀ i, LinearOrder (κ i)]

instance : LinearOrder (RefIdx κ) :=
  let e := (equiv (κ := κ)).trans toLex
  LinearOrder.lift' e e.injective

lemma lt_of_fst_lt {x y : RefIdx κ} (h : x.1 < y.1) : x < y :=
  Sigma.Lex.left _ _ h

lemma monotone_fst : Monotone (fst : RefIdx κ → _) :=
  fun _ _ h => le_of_not_gt fun h' => h.not_gt (lt_of_fst_lt h')

lemma strictMono_mk (i : ι) : StrictMono (mk (κ := κ) i) :=
  fun _ _ h => Sigma.Lex.right _ _ h

@[simp]
lemma mk_lt_mk {i : ι} {x y : κ i} : mk i x < mk i y ↔ x < y :=
  (strictMono_mk i).lt_iff_lt

@[simp]
lemma mk_le_mk {i : ι} {x y : κ i} : mk i x ≤ mk i y ↔ x ≤ y :=
  (strictMono_mk i).le_iff_le

end RefIdx

section Refinement

variable [Fintype ι] [LinearOrder ι]
variable {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, LinearOrder (κ i)]

/-- Composite partition by sub-blocks. -/
abbrev refine (s : Blocks n ι) (t : ∀ i, Blocks (s.size i) (κ i)) :
    Blocks n (RefIdx κ) where
  size x := (t x.1).size x.2
  total := by
    rw [RefIdx.sum_eq]
    exact (Finset.sum_congr rfl fun i _ => (t i).total).trans s.total

variable (s : Blocks n ι) (t : ∀ i, Blocks (s.size i) (κ i))

lemma size_refine (i : ι) (j : κ i) :
    (s.refine t).size ⟨i,j⟩ = (t i).size j := rfl

lemma coord_refine (i : ι) (j : κ i) (x : Fin ((t i).size j)) :
    (s.refine t).coord ⟨i,j⟩ x = s.coord i ((t i).coord j x) := by
  refine (s.refine t).coord_unique
    (fun z y => s.coord z.1 ((t z.1).coord z.2 y)) ?_ ?_ ⟨i,j⟩ x
  · intro z y w h
    exact s.strictMono_coord _ ((t _).strictMono_coord _ h)
  · rintro ⟨k,a⟩ ⟨l,b⟩ h y w
    have hkl : k ≤ l := RefIdx.monotone_fst h.le
    rcases hkl.lt_or_eq with hkl | rfl
    · exact s.coord_lt_coord_of_lt hkl _ _
    · exact s.strictMono_coord _ ((t k).coord_lt_coord_of_lt (RefIdx.mk_lt_mk.mp h) _ _)

lemma idx_refine_coord (i : ι) (x : Fin (s.size i)) :
    (s.refine t).idx (s.coord i x) = ⟨i,(t i).idx x⟩ := by
  obtain ⟨j,z,rfl⟩ := (t i).exists_coord x
  rw [← coord_refine, idx_coord, idx_coord]

lemma fst_idx_refine (a : Fin n) : ((s.refine t).idx a).1 = s.idx a := by
  obtain ⟨i,x,rfl⟩ := s.exists_coord a
  rw [idx_refine_coord, idx_coord]

end Refinement

end Blocks
end OAI.NumberTheory.Langlands
