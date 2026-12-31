module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Marker
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Operations between matrix markers

Pinouts with square shape. Operator, column and row; the row
uses the transposed matrix (trace pairing, no conjugation).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal

open Matrix
open scoped Kronecker

variable {n : ℕ} {R : Type*}
local notation "M" => Matrix (Fin n) (Fin n) R

/-- Column. -/
def colPin (A : M) : Matrix (Sq n) (Sq 1) R := of fun i _ => A i.1 i.2

/-- Row (dual via trace). -/
def rowPin (A : M) : Matrix (Sq 1) (Sq n) R := of fun _ i => A i.2 i.1

/-- Left action on the square. -/
def opPin [Semiring R] (A : M) : Matrix (Sq n) (Sq n) R :=
  A ⊗ₖ 1

variable [Semiring R] (A B : Matrix (Fin n) (Fin n) R)

lemma opPin_apply (i j) : opPin A i j = if i.2 = j.2 then A i.1 j.1 else 0 := by
  rcases i with ⟨_,_⟩; rcases j with ⟨_,_⟩
  simp [opPin, one_apply, mul_ite]

lemma opPin_one : opPin (1 : M) = 1 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [opPin_apply, one_apply, @and_comm (i = k), ← ite_and]

lemma opPin_smul (a : R) : opPin (a • A) = a • opPin A := by
  ext i j
  simp [opPin_apply, mul_ite]

lemma colPin_smul (a : R) : colPin (a • A) = a • colPin A := rfl

lemma rowPin_smul (a : R) : rowPin (a • A) = a • rowPin A := rfl

lemma row_mul_colPin : rowPin A * colPin B = (A * B).trace • 1 := by
  ext i j
  simp [mul_apply, rowPin, colPin, one_apply, Subsingleton.elim i j,
    trace, Fintype.sum_prod_type_right]

lemma opPin_apply_mul {m : Type*} (C : Matrix (Sq n) m R) (i : Sq n) (j : m) :
    (opPin A * C) i j = ∑ k, A i.1 k * C (k, i.2) j := by
  simp [mul_apply, opPin_apply, Fintype.sum_prod_type, ite_mul]

lemma opPin_apply_mul' {m : Type*} (C : Matrix m (Sq n) R) (i : m) (j : Sq n) :
    (C * opPin A) i j = ∑ k, C i (k, j.2) * A k j.1 := by
  simp [mul_apply, opPin_apply, Fintype.sum_prod_type, mul_ite]

lemma opPin_mul : opPin (A * B) = opPin A * opPin B := by
  ext i j
  rw [opPin_apply_mul]
  by_cases h : i.2 = j.2 <;> simp [opPin_apply, h, mul_apply]

lemma colPin_mul : colPin (A * B) = opPin A * colPin B := by
  ext
  rw [opPin_apply_mul]
  rfl

lemma rowPin_mul : rowPin (A * B) = rowPin A * opPin B := by
  ext
  rw [opPin_apply_mul']
  rfl

end OAI.NumberTheory.Langlands.BlochKato.Cal
