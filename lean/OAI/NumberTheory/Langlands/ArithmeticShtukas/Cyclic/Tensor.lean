module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.StepIndex

/-!
# Tensor notation for cyclic Satake

We work with explicit bases (exterior powers of standard bases in each leg).
`Mat A B R` goes **from** `A` **to** `B`, i.e. `B` indexes the rows.
Tensors are column vectors, implemented as matrices out of the empty word.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open LatticeModifications Step
open scoped Matrix

/-- A sequence of minuscule modifications. -/
abbrev Word (n : ℕ) (E : Type) := List (Step n E)

variable {n : ℕ} {E R : Type} {A B A' B' : Word n E}

/-- The word with labels permuted by `θ`. -/
abbrev relabel (θ : E → E) (A : Word n E) : Word n E := A.map (Step.map θ)

/-- Matrices from `A` to `B`. -/
abbrev Mat (A B : Word n E) (R : Type) := Matrix (Idxs B) (Idxs A) R

/-- Tensors (column vectors indexed by a word). -/
abbrev Vec (A : Word n E) (R : Type) := Mat [] A R

/-- Rename by permuting the factors. -/
def rename (θ : E → E) (f : Mat A B R) : Mat (relabel θ A) (relabel θ B) R :=
  Matrix.reindex (Idxs.rename θ B) (Idxs.rename θ A) f

/-- Dual map (includes reversing the words). -/
def dualMat (f : Mat A B R) : Mat (dual B) (dual A) R :=
  Matrix.reindex (Idxs.dual A) (Idxs.dual B) fᵀ

variable [CommRing R]

/-- Tensor product of matrices with the indicated concatenation of words. -/
def tensor (f : Mat A A' R) (g : Mat B B' R) : Mat (A ++ B) (A' ++ B') R :=
  Matrix.reindex (Idxs.join A' B') (Idxs.join A B) (Matrix.kronecker f g)

/-- A permutation between word bases, written as a matrix. -/
def permMat (e : Idxs A ≃ Idxs B) : Mat A B R :=
  (1 : Matrix (Idxs B) (Idxs B) R).submatrix id e

/-- Cast along a word equality. -/
def ident (h : A = B) : Mat A B R :=
  permMat (Idxs.cast h)

/-- Exchange. -/
def swap (A B : Word n E) : Mat (A ++ B) (B ++ A) R :=
  permMat ((Idxs.join A B).symm.trans ((Equiv.prodComm _ _).trans (Idxs.join B A)))

/-- Coevaluation. -/
def cup (A : Word n E) : Vec (dual A ++ A) R :=
  Matrix.of fun i _ =>
    let ij := (Idxs.join _ _).symm i
    (1 : Mat A A R) ((Idxs.dual _).symm ij.1) ij.2


end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
