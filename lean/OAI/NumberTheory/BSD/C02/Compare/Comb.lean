module

public import OAI.NumberTheory.BSD.C02.Slot
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Basic.Real.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02

open Matrix
open scoped Kronecker Classical

/-- Columns of a basis indexed by an unspecified slot, with scores. -/
structure Comb (K : Type) [CommSemiring K] (A : Slot) where
  col : Slot
  mat : Matrix A col K
  inv : Matrix col A K
  right [DecidableEq A] : mat * inv = 1
  left [DecidableEq col] : inv * mat = 1
  score : col → ℝ

namespace Comb

variable {K L : Type} [CommSemiring K] [CommSemiring L] {A B : Slot}

def map (b : Comb K A) (f : K →+* L) : Comb L A where
  col := b.col
  mat := b.mat.map f
  inv := b.inv.map f
  right {_} := by
    rw [← Matrix.map_mul, b.right]
    exact Matrix.map_one _ (map_zero f) (map_one f)
  left {_} := by
    rw [← Matrix.map_mul, b.left]
    exact Matrix.map_one _ (map_zero f) (map_one f)
  score := b.score

/-- Inverse transpose with negated scores. -/
def dual (b : Comb K A) : Comb K A where
  col := b.col
  mat := b.invᵀ
  inv := b.matᵀ
  right {_} := by rw [← transpose_mul, b.right, transpose_one]
  left {_} := by rw [← transpose_mul, b.left, transpose_one]
  score i := -b.score i

def shift (b : Comb K A) (r : ℝ) : Comb K A := { b with score := fun i => b.score i + r }
def dilate (b : Comb K A) (r : ℝ) : Comb K A := { b with score := fun i => r * b.score i }

/-- Smart constructor, for checking the equations with one pair of DecidableEq instances. -/
def of (A C : Slot) [i : DecidableEq A] [j : DecidableEq C]
    (mat : Matrix A C K) (inv : Matrix C A K) (right : mat * inv = 1) (left : inv * mat = 1)
    (score : C → ℝ) : Comb K A where
  col := C
  mat := mat
  inv := inv
  right {_} := by
    rename_i i'
    obtain rfl : i' = i := Subsingleton.elim _ _
    exact right
  left {_} := by
    rename_i j'
    obtain rfl : j' = j := Subsingleton.elim _ _
    exact left
  score := score

def diag (K : Type) [CommSemiring K] (A : Slot) (f : A → ℝ) : Comb K A :=
  of A A 1 1 (Matrix.one_mul _) (Matrix.one_mul _) f

private theorem one_unique (R : Type) [Zero R] [One R] (α : Type) (i j : DecidableEq α) :
    (letI := i; (1 : Matrix α α R)) = (letI := j; (1 : Matrix α α R)) := by
  cases Subsingleton.elim i j; rfl

theorem mat_diag (f : A → ℝ) [DecidableEq A] :
    (diag K A f).mat = (1 : Matrix A A K) := one_unique _ _ _ _

theorem inv_diag (f : A → ℝ) [DecidableEq A] :
    (diag K A f).inv = (1 : Matrix A A K) := one_unique _ _ _ _

def reix (b : Comb K A) (e : A ≃ B) : Comb K B :=
  of B b.col (b.mat.submatrix e.symm (Equiv.refl _)) (b.inv.submatrix (Equiv.refl _) e.symm)
    (by rw [submatrix_mul_equiv, b.right, submatrix_one_equiv])
    (by rw [submatrix_mul_equiv, b.left, submatrix_one_equiv])
    b.score

def prod (a : Comb K A) (b : Comb K B) : Comb K (A * B) :=
  letI : DecidableEq (A * B : Slot) := inferInstanceAs (DecidableEq (A × B))
  letI : DecidableEq (a.col * b.col : Slot) := inferInstanceAs (DecidableEq (a.col × b.col))
  of (A * B) (a.col * b.col) (a.mat ⊗ₖ b.mat) (a.inv ⊗ₖ b.inv)
    (by rw [← mul_kronecker_mul, a.right, b.right, one_kronecker_one])
    (by rw [← mul_kronecker_mul, a.left, b.left, one_kronecker_one])
    (fun i => a.score i.1 + b.score i.2)

def sum (a : Comb K A) (b : Comb K B) : Comb K (A + B) :=
  letI : DecidableEq (A + B : Slot) := inferInstanceAs (DecidableEq (A ⊕ B))
  letI : DecidableEq (a.col + b.col : Slot) := inferInstanceAs (DecidableEq (a.col ⊕ b.col))
  of (A + B) (a.col + b.col) (fromBlocks a.mat 0 0 b.mat) (fromBlocks a.inv 0 0 b.inv)
    (by rw [fromBlocks_multiply]; simp [a.right, b.right, fromBlocks_one])
    (by rw [fromBlocks_multiply]; simp [a.left, b.left, fromBlocks_one])
    (Sum.elim a.score b.score)

variable {R : Type} [CommRing R]

/-- Shear basis with domain scored high. Right-hand orientation of a graph ray. -/
def graph (A B : Slot) (M : Matrix B A R) : Comb R (A + B) :=
  letI : DecidableEq (A + B : Slot) := inferInstanceAs (DecidableEq (A ⊕ B))
  of (A + B) (A + B) (fromBlocks 1 0 M 1) (fromBlocks 1 0 (-M) 1)
    (by rw [fromBlocks_multiply]; simp [fromBlocks_one])
    (by rw [fromBlocks_multiply]; simp [fromBlocks_one])
    (Sum.elim (fun _ => 1) (fun _ => 0))

theorem mat_graph (M : Matrix B A R) [DecidableEq A] [DecidableEq B] :
    (graph A B M).mat = fromBlocks (1 : Matrix A A R) 0 M (1 : Matrix B B R) :=
  congrArg₂ (fun x y => fromBlocks x 0 M y) (one_unique _ _ _ _) (one_unique _ _ _ _)

theorem inv_graph (M : Matrix B A R) [DecidableEq A] [DecidableEq B] :
    (graph A B M).inv = fromBlocks (1 : Matrix A A R) 0 (-M) (1 : Matrix B B R) :=
  congrArg₂ (fun x y => fromBlocks x 0 (-M) y) (one_unique _ _ _ _) (one_unique _ _ _ _)

end Comb
end OAI.NumberTheory.BSD.C02
