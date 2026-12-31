module

public import Mathlib.GroupTheory.Perm.Basic
public import OAI.NumberTheory.Langlands.Blocks.Blocks

/-!
# Relative-position tables between block partitions

Such a "wire" indexes a pattern connecting the blocks; it determines refinements
of both partitions with matching subblock lengths, and an associated permutation.
Used to index double cosets between parabolics.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Blocks

variable {n : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [LinearOrder ι] [LinearOrder κ]
variable (s : Blocks n ι) (t : Blocks n κ)

/-- Table with given row and column sums. -/
@[ext]
structure Wire (s : Blocks n ι) (t : Blocks n κ) where
  num : ι → κ → ℕ
  row_sum (i : ι) : ∑ j, num i j = s.size i
  col_sum (j : κ) : ∑ i, num i j = t.size j

namespace Wire

variable {s t} (w : s.Wire t)

/-- Refinement within left (row) block i. -/
abbrev row (i : ι) : Blocks (s.size i) κ :=
  ⟨w.num i, w.row_sum i⟩

/-- Refinement within right (column) block j. -/
abbrev col (j : κ) : Blocks (t.size j) ι :=
  ⟨fun i => w.num i j, w.col_sum j⟩

lemma exists_row (a : Fin n) :
    ∃ i j x, s.coord i ((w.row i).coord j x) = a := by
  obtain ⟨i,y,rfl⟩ := s.exists_coord a
  obtain ⟨j,x,rfl⟩ := (w.row i).exists_coord y
  exact ⟨i,j,x,rfl⟩

lemma exists_col (a : Fin n) :
    ∃ i j x, t.coord j ((w.col j).coord i x) = a := by
  obtain ⟨j,y,rfl⟩ := t.exists_coord a
  obtain ⟨i,x,rfl⟩ := (w.col j).exists_coord y
  exact ⟨i,j,x,rfl⟩

/-- The standard permutation attached to a wire: takes (j,i)-column subblock to
(i,j)-row subblock, preserving order there. -/
def perm : Equiv.Perm (Fin n) :=
  let e : (Σ j, Σ i, Fin (w.num i j)) ≃ (Σ i, Σ j, Fin (w.num i j)) :=
    ⟨fun a => ⟨a.2.1,a.1,a.2.2⟩, fun b => ⟨b.2.1,b.1,b.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  t.equiv.symm.trans <|
    (Equiv.sigmaCongrRight (fun j => (w.col j).equiv.symm)).trans <| e.trans <|
    (Equiv.sigmaCongrRight (fun i => (w.row i).equiv)).trans s.equiv

@[simp]
lemma perm_coord (i : ι) (j : κ) (x : Fin (w.num i j)) :
    w.perm (t.coord j ((w.col j).coord i x)) = s.coord i ((w.row i).coord j x) := by
  simp [perm, equiv_apply]

@[simp]
lemma inv_perm_coord (i : ι) (j : κ) (x : Fin (w.num i j)) :
    w.perm⁻¹ (s.coord i ((w.row i).coord j x)) = t.coord j ((w.col j).coord i x) := by
  rw [← perm_coord]
  exact Equiv.symm_apply_apply _ _

end Wire

lemma count_idx (i : ι) :
    (∑ a : Fin n, if s.idx a = i then 1 else 0) = s.size i := by
  rw [s.sum_coord, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

/-- Table read from any permutation. -/
def wireOf (p : Equiv.Perm (Fin n)) : s.Wire t where
  num i j := ∑ a, if s.idx (p a) = i ∧ t.idx a = j then 1 else 0
  row_sum i := by
    rw [Finset.sum_comm, ← count_idx]
    refine Fintype.sum_equiv p _ _ (fun a => ?_)
    by_cases h : s.idx (p a) = i <;> simp [h]
  col_sum j := by
    rw [Finset.sum_comm, ← count_idx]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : t.idx a = j <;> simp [h]

lemma wireOf_num (p : Equiv.Perm (Fin n)) (i : ι) (j : κ) :
    (s.wireOf t p).num i j = ∑ a, if s.idx (p a) = i ∧ t.idx a = j then 1 else 0 := rfl

variable {s t}

@[simp]
lemma wireOf_perm (w : s.Wire t) : s.wireOf t w.perm = w := by
  ext i j
  rw [wireOf_num, t.sum_coord, Finset.sum_eq_single j]
  · rw [(w.col j).sum_coord, Finset.sum_eq_single i]
    · simp [Wire.col]
    · intro i' _ hi
      simp [hi]
    · simp
  · intro j' _ hj
    simp [hj]
  · simp

instance : Finite (s.Wire t) :=
  Finite.of_injective _ (Function.LeftInverse.injective wireOf_perm)

noncomputable instance : Fintype (s.Wire t) := Fintype.ofFinite _

instance : Nonempty (s.Wire t) := ⟨s.wireOf t 1⟩

lemma wireOf_eq_iff {p q : Equiv.Perm (Fin n)} :
    s.wireOf t p = s.wireOf t q ↔
      ∃ σ : Equiv.Perm (Fin n), ∀ a,
        s.idx (q (σ a)) = s.idx (p a) ∧ t.idx (σ a) = t.idx a := by
  constructor
  · intro h
    let f (p : Equiv.Perm (Fin n)) (a : Fin n) := (s.idx (p a), t.idx a)
    have hc (r : Equiv.Perm (Fin n)) (z : ι × κ) :
        Fintype.card {a // f r a = z} = (s.wireOf t r).num z.1 z.2 := by
      cases z
      simp [wireOf_num, f, Fintype.card_subtype]
    let e (z : ι × κ) : {a // f p a = z} ≃ {a // f q a = z} :=
      Fintype.equivOfCardEq (by rw [hc,hc,h])
    exact ⟨Equiv.ofFiberEquiv e, fun a => Prod.mk.inj (Equiv.ofFiberEquiv_map e a)⟩
  · rintro ⟨σ,h⟩
    ext i j
    rw [wireOf_num,wireOf_num]
    exact Fintype.sum_equiv σ _ _ fun a => by rw [(h a).1,(h a).2]

end OAI.NumberTheory.Langlands.Blocks
