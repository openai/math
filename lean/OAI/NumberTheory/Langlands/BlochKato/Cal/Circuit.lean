module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Stack.StackMore
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Order.Filter.Basic

/-!
# Circuits

A relation between word linear operations on markers in two stacks and complex operations.
We axiomatize closure under matrix formulas rather than a particular list of allowed gates.
This smooths composing packages which grow the list of established incidences.

Cf. sw:C1 ("circuits") and sr:th:10:cal ("graph coefficients").
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal

open Filter Matrix

variable {I κ : Type}

/-- A system of marker wires closed under linear circuitry.
Direction: column marker coordinates (input) to row marker coordinates (output).
`C S T A M` means: the physical family of matrices `A`, from Stack `S` to Stack `T`,
is paired with the complex matrix `M`. -/
structure Circuit (q : Filter I) (W : I → Type) [∀ i, CommRing (W i)] (E : κ → Type) where
  allows {m n : Type} [Fintype m] [Fintype n] :
    Stack E m → Stack E n → (∀ i, Matrix n m (W i)) → Matrix n m ℂ → Prop
  congr {m n : Type} [Fintype m] [Fintype n] {S : Stack E m} {T : Stack E n} {A A' M M'} :
    allows S T A M → (∀ᶠ i in q, A i = A' i) → M = M' → allows S T A' M'
  zero {m n : Type} [Fintype m] [Fintype n] (S : Stack E m) (T : Stack E n) :
    allows S T 0 0
  id {m : Type} [Fintype m] [DecidableEq m] (S : Stack E m) : allows S S 1 1
  mul {m n p : Type} [Fintype m] [Fintype n] [Fintype p] {S : Stack E m}
      {T : Stack E n} {U : Stack E p} {A M B N} :
    allows T U B N → allows S T A M → allows S U (fun i ↦ B i * A i) (N * M)
  inv {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
      {S : Stack E m} {T : Stack E n} {A M} {B : ∀ i, Matrix m n (W i)}
      {N : Matrix m n ℂ} :
    allows S T A M →
    (∀ᶠ i in q, A i * B i = 1 ∧ B i * A i = 1) → M * N = 1 → N * M = 1 → allows T S B N
  rows {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
      {S : Stack E m} {T : Stack E n} {U : Stack E p} {A M B N} :
    allows S T A M → allows S U B N →
    allows S (T.sum U) (fun i ↦ fromRows (A i) (B i)) (fromRows M N)
  cols {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
      {S : Stack E m} {T : Stack E n} {U : Stack E p} {A M B N} :
    allows S U A M → allows T U B N →
    allows (S.sum T) U (fun i ↦ fromCols (A i) (B i)) (fromCols M N)

  reindex {m n p r : Type} [Fintype m] [Fintype n] [Fintype p] [Fintype r]
      {S : Stack E m} {T : Stack E n} {A M} :
    allows S T A M → ∀ (s : m ≃ p) (t : n ≃ r),
    allows (S.reindex s) (T.reindex t) (fun i ↦ Matrix.reindex t s (A i)) (Matrix.reindex t s M)

namespace Circuit

variable {q : Filter I} {W : I → Type} [∀ i, CommRing (W i)] {E : κ → Type}

instance : CoeFun (Circuit q W E) (fun _ ↦ ∀ {m n : Type} [Fintype m] [Fintype n],
    Stack E m → Stack E n → (∀ i, Matrix n m (W i)) → Matrix n m ℂ → Prop) :=
  ⟨fun C ↦ @Circuit.allows _ _ _ _ _ _ C⟩

variable (C : Circuit q W E)
variable {m n p r : Type} [fm : Fintype m] [ftn : Fintype n] [Fintype p] [Fintype r]
variable {S : Stack E m} {T : Stack E n} {U : Stack E p} {V : Stack E r}

lemma rows_iff {A M B N} :
    C S (T.sum U) (fun i ↦ fromRows (A i) (B i)) (fromRows M N) ↔ C S T A M ∧ C S U B N := by
  classical
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun h ↦ C.rows h.1 h.2⟩
  · simpa only [fromCols_mul_fromRows, Pi.one_apply, Pi.zero_apply, Matrix.one_mul,
      Matrix.zero_mul, add_zero] using C.mul (C.cols (C.id T) (C.zero U T)) h
  · simpa only [fromCols_mul_fromRows, Pi.one_apply, Pi.zero_apply, Matrix.one_mul,
      Matrix.zero_mul, zero_add] using C.mul (C.cols (C.zero T U) (C.id U)) h

lemma cols_iff {A M B N} :
    C (S.sum T) U (fun i ↦ fromCols (A i) (B i)) (fromCols M N) ↔ C S U A M ∧ C T U B N := by
  classical
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun h ↦ C.cols h.1 h.2⟩
  · simpa only [fromCols_mul_fromRows, Pi.one_apply, Pi.zero_apply, Matrix.mul_one,
      Matrix.mul_zero, add_zero] using C.mul h (C.rows (C.id S) (C.zero S T))
  · simpa only [fromCols_mul_fromRows, Pi.one_apply, Pi.zero_apply, Matrix.mul_one,
      Matrix.mul_zero, zero_add] using C.mul h (C.rows (C.zero T S) (C.id T))

lemma blocks_iff {A B A' B' M N M' N'} :
    C (S.sum T) (U.sum V) (fun i ↦ fromBlocks (A i) (B i) (A' i) (B' i)) (fromBlocks M N M' N') ↔
    (C S U A M ∧ C T U B N) ∧ (C S V A' M' ∧ C T V B' N') := by
  simp only [← fromRows_fromCols_eq_fromBlocks, C.rows_iff, C.cols_iff]

lemma blocks {A B A' B' M N M' N'}
    (ha : C S U A M) (hb : C T U B N) (ha' : C S V A' M') (hb' : C T V B' N') :
    C (S.sum T) (U.sum V) (fun i ↦ fromBlocks (A i) (B i) (A' i) (B' i)) (fromBlocks M N M' N') :=
  C.blocks_iff.2 ⟨⟨ha, hb⟩, ha', hb'⟩

lemma add {A M B N} (ha : C S T A M) (hb : C S T B N) : C S T (fun i ↦ A i + B i) (M + N) := by
  classical
  simpa only [fromCols_mul_fromRows, Pi.one_apply, Matrix.one_mul] using
    C.mul (C.cols (C.id T) (C.id T)) (C.rows ha hb)

lemma neg {A M} (ha : C S T A M) : C S T (fun i ↦ -A i) (-M) := by
  classical
  have u := C.blocks (C.id T) ha (C.zero T S) (C.id S)
  suffices C (T.sum S) (T.sum S)
      (fun i ↦ fromBlocks 1 (-A i) 0 1) (fromBlocks 1 (-M) 0 1) from
    (C.blocks_iff.mp this).1.2
  refine C.inv u (.of_forall ?_) ?_ ?_ <;> simp [fromBlocks_multiply]

lemma sub {A M B N} (ha : C S T A M) (hb : C S T B N) : C S T (fun i ↦ A i - B i) (M - N) := by
  simpa only [sub_eq_add_neg] using C.add ha (C.neg hb)

lemma sum {α : Type*} {s : Finset α} {A : α → ∀ i, Matrix n m (W i)} {M : α → Matrix n m ℂ}
    (h : ∀ a ∈ s, C S T (A a) (M a)) :
    C S T (fun i ↦ ∑ a ∈ s, A a i) (∑ a ∈ s, M a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact C.zero S T
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact C.add (h _ (Finset.mem_insert_self ..)) (ih fun _ hb ↦ h _ (Finset.mem_insert_of_mem hb))

/-- Intersection of any family of allowed-circuit conventions. In particular, the least
convention containing any given primitives can be defined by intersecting. -/
def all (P : Circuit q W E → Prop) : Circuit q W E where
  allows S T A M := ∀ C, P C → C S T A M
  congr h e e' C hC := C.congr (h C hC) e e'
  zero S T C _ := C.zero S T
  id S C _ := C.id S
  mul h k C hC := C.mul (h C hC) (k C hC)
  inv h e e₁ e₂ C hC := C.inv (h C hC) e e₁ e₂
  rows h k C hC := C.rows (h C hC) (k C hC)
  cols h k C hC := C.cols (h C hC) (k C hC)
  reindex h s t C hC := C.reindex (h C hC) s t

lemma rows_sum {A : ∀ i, Matrix (n ⊕ p) m (W i)} {M : Matrix (n ⊕ p) m ℂ} :
    C S (T.sum U) A M ↔
    C S T (fun i ↦ (A i).toRows₁) M.toRows₁ ∧ C S U (fun i ↦ (A i).toRows₂) M.toRows₂ := by
  rw [← C.rows_iff]
  simp only [fromRows_toRows]

lemma cols_sum {A : ∀ i, Matrix p (m ⊕ n) (W i)} {M : Matrix p (m ⊕ n) ℂ} :
    C (S.sum T) U A M ↔
    C S U (fun i ↦ (A i).toCols₁) M.toCols₁ ∧ C T U (fun i ↦ (A i).toCols₂) M.toCols₂ := by
  rw [← C.cols_iff]
  simp only [fromCols_toCols]

lemma cols_reindex (e : m ≃ p) {A : ∀ i, Matrix n p (W i)} {M : Matrix n p ℂ} :
    C (S.reindex e) T A M ↔
    C S T (fun i ↦ (A i).submatrix _root_.id e) (M.submatrix _root_.id e) := by
  constructor
  · intro h
    simpa only [← Stack.reindex_trans, Equiv.self_trans_symm, Stack.reindex_refl] using!
      C.reindex h e.symm (.refl _)
  · intro h
    simpa [Matrix.reindex_apply] using C.reindex h e (.refl _)

lemma rows_reindex (e : n ≃ p) {A : ∀ i, Matrix p m (W i)} {M : Matrix p m ℂ} :
    C S (T.reindex e) A M ↔
    C S T (fun i ↦ (A i).submatrix e _root_.id) (M.submatrix e _root_.id) := by
  constructor
  · intro h
    simpa only [← Stack.reindex_trans, Equiv.self_trans_symm, Stack.reindex_refl] using!
      C.reindex h (.refl _) e.symm
  · intro h
    simpa [Matrix.reindex_apply] using C.reindex h (.refl _) e

variable [∀ k, Fintype (E k)] [∀ k, Nonempty (E k)]

lemma row_blocks (A : ∀ i, Matrix n m (W i)) (M : Matrix n m ℂ) :
    C S T A M ↔
    ∀ b ∈ T, C S (.single E b.kind) (fun i ↦ (A i).submatrix b.emb _root_.id)
      (M.submatrix b.emb _root_.id) := by
  induction n, ftn, T using Stack.induction with
  | nil =>
    simp only [Stack.notMem_nil, IsEmpty.forall_iff, implies_true, iff_true]
    exact C.congr (C.zero ..) (.of_forall fun _ ↦ Subsingleton.elim ..) (Subsingleton.elim ..)
  | single =>
    simp; rfl
  | sum h k =>
    rw [C.rows_sum, h, k, Stack.forall_mem_sum]
    rfl
  | reindex h e =>
    rw [C.rows_reindex, h, Stack.forall_mem_reindex]
    rfl

lemma col_blocks (A : ∀ i, Matrix n m (W i)) (M : Matrix n m ℂ) :
    C S T A M ↔
    ∀ a ∈ S, C (.single E a.kind) T (fun i ↦ (A i).submatrix _root_.id a.emb)
      (M.submatrix _root_.id a.emb) := by
  induction m, fm, S using Stack.induction with
  | nil =>
    simp only [Stack.notMem_nil, IsEmpty.forall_iff, implies_true, iff_true]
    exact C.congr (C.zero ..) (.of_forall fun _ ↦ Subsingleton.elim ..) (Subsingleton.elim ..)
  | single =>
    simp; rfl
  | sum h k =>
    rw [C.cols_sum, h, k, Stack.forall_mem_sum]
    rfl
  | reindex h e =>
    rw [C.cols_reindex, h, Stack.forall_mem_reindex]
    rfl

/-- For a wire between stacks, it suffices (and is necessary) to wire each
block pair independently. -/
lemma blockwise {A : ∀ i, Matrix n m (W i)} {M : Matrix n m ℂ} :
    C S T A M ↔
    ∀ a ∈ S, ∀ b ∈ T,
      C (.single E a.kind) (.single E b.kind)
        (fun i ↦ (A i).submatrix b.emb a.emb) (M.submatrix b.emb a.emb) := by
  rw [C.col_blocks]
  refine forall_congr' fun a ↦ imp_congr_right fun _ ↦ ?_
  rw [C.row_blocks]
  rfl

lemma submatrix {A : ∀ i, Matrix n m (W i)} {M : Matrix n m ℂ}
    (h : C S T A M) {u : p ↪ m} {v : r ↪ n} (hu : U.Maps S u) (hv : V.Maps T v) :
    C U V (fun i ↦ (A i).submatrix v u) (M.submatrix v u) :=
  C.blockwise.mpr fun _ ha _ hb ↦ (C.blockwise.mp h) _ (hu _ ha) _ (hv _ hb)

lemma projection [DecidableEq n] {u : m ↪ n} (h : S.Maps T u) :
    C T S (fun i ↦ (1 : Matrix n n (W i)).submatrix u _root_.id)
      ((1 : Matrix n n ℂ).submatrix u _root_.id) :=
  C.submatrix (C.id T) (u := .refl _) (fun _ ha ↦ ha) h

lemma inclusion [DecidableEq n] {u : m ↪ n} (h : S.Maps T u) :
    C S T (fun i ↦ (1 : Matrix n n (W i)).submatrix _root_.id u)
      ((1 : Matrix n n ℂ).submatrix _root_.id u) :=
  C.submatrix (C.id T) (v := .refl _) h (fun _ ha ↦ ha)

end Circuit
end OAI.NumberTheory.Langlands.BlochKato.Cal
