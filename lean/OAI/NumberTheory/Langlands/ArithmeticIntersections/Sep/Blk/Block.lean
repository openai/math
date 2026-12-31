module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Block matrix calculus
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

namespace Blk

open scoped Classical
open Matrix
variable {F : Type} [Field F] {S I J K I' J' K' A B C : Type}

/-- Identity without decidability dependency. -/
def eye : Matrix I I F := 1

lemma eye_eq [DecidableEq I] : (eye : Matrix I I F) = 1 := by
  ext; simp [eye, one_apply]

@[simp] lemma mul_eye [Fintype J] (M : Matrix I J F) : M * eye = M :=
  Matrix.mul_one M

@[simp] lemma eye_mul [Fintype I] (M : Matrix I J F) : eye * M = M :=
  Matrix.one_mul M

/-- Transport matrix along a bijection. -/
def move (F : Type) [Field F] (e : I ≃ J) : Matrix J I F :=
  Matrix.of fun j i => if j = e i then 1 else 0

lemma move_apply [DecidableEq J] (e : I ≃ J) (j : J) (i : I) :
    (move F e j i : F) = if j = e i then 1 else 0 := by simp [move]

set_option backward.isDefEq.respectTransparency.types false in
@[simp] lemma mul_move [Fintype J] (M : Matrix K J F) (e : I ≃ J) k i :
    (M * move F e) k i = M k (e i) := by
  simp [Matrix.mul_apply, move]

set_option backward.isDefEq.respectTransparency.types false in
@[simp] lemma move_mul [Fintype I] (M : Matrix I K F) (e : I ≃ J) j k :
    (move F e * M) j k = M (e.symm j) k := by
  simp [Matrix.mul_apply, move, ← Equiv.symm_apply_eq]

set_option backward.isDefEq.respectTransparency.types false in
lemma move_refl : move F (.refl I) = eye := by ext; simp [move, eye, one_apply]

lemma move_move [Fintype J] (e : I ≃ J) (f : J ≃ K) :
    move F f * move F e = move F (e.trans f) := by
  ext; rw [mul_move]; rfl

lemma re_mul [Fintype J] [Fintype B] (r : I ≃ A) (s : J ≃ B) (t : K ≃ C)
    (M : Matrix I J F) (N : Matrix J K F) :
    reindex r s M * reindex s t N = reindex r t (M * N) :=
  submatrix_mul_equiv M N r.symm s.symm t.symm

omit [Field F] in
lemma re_apply (r : I ≃ A) (s : J ≃ B) (M : Matrix I J F) i j :
    reindex r s M (r i) (s j) = M i j := by simp

lemma re_eye (r : I ≃ A) : reindex r r eye = (eye : Matrix A A F) := by
  ext; simp [eye, one_apply]

lemma kron_mul [Fintype J] [Fintype J']
    (M : Matrix I J F) (N : Matrix J K F) (M' : Matrix I' J' F) (N' : Matrix J' K' F) :
    M.kronecker M' * N.kronecker N' = (M * N).kronecker (M' * N') :=
  (mul_kronecker_mul ..).symm

lemma kron_eye : kronecker eye eye = (eye : Matrix (I × I') (I × I') F) := by
  simp only [eye_eq]
  exact one_kronecker_one

lemma blocks_mul [Fintype J] [Fintype J']
    (M : Matrix I J F) (N : Matrix J K F) (M' : Matrix I' J' F) (N' : Matrix J' K' F) :
    fromBlocks M 0 0 M' * fromBlocks N 0 0 N' = fromBlocks (M * N) 0 0 (M' * N') := by
  simp [fromBlocks_multiply]

lemma blocks_eye :
    fromBlocks eye 0 0 eye = (eye : Matrix (I ⊕ I') (I ⊕ I') F) := by
  rw [eye_eq, eye_eq, eye_eq, fromBlocks_one]

/-- Repeat the same matrix diagonally. -/
def stamp (r : S × I ≃ A) (c : S × J ≃ B) (M : Matrix I J F) : Matrix A B F :=
  reindex r c (kronecker eye M)

lemma stamp_apply [DecidableEq S]
    (r : S × I ≃ A) (c : S × J ≃ B) (M : Matrix I J F) s t i j :
    stamp r c M (r (s,i)) (c (t,j)) = if s = t then M i j else 0 := by
  rw [stamp, re_apply, eye_eq]
  simp [kronecker, one_apply]

lemma stamp_mul [Fintype S] [Fintype J] [Fintype B]
    (r : S × I ≃ A) (s : S × J ≃ B) (t : S × K ≃ C)
    (M : Matrix I J F) (N : Matrix J K F) :
    stamp r s M * stamp s t N = stamp r t (M * N) := by
  simp only [stamp, re_mul, kron_mul, eye_mul]

lemma stamp_eye (r : S × I ≃ A) : stamp r r eye = (eye : Matrix A A F) := by
  rw [stamp, kron_eye, re_eye]

/-- Extend an arrow on rows by a permutation on tapes. -/
def lane (e : J' ≃ I') (M : Matrix I J F) : Matrix (I × I') (J × J') F :=
  M.kronecker (move F e)

lemma lane_apply [DecidableEq I'] (e : J' ≃ I') (M : Matrix I J F) i j :
    lane e M i j = if i.2 = e j.2 then M i.1 j.1 else 0 := by
  simp [lane, kronecker, move_apply]

lemma lane_eye :
    lane (.refl I') eye = (eye : Matrix (I × I') (I × I') F) := by
  rw [lane, move_refl, kron_eye]

lemma lane_mul [Fintype J] [Fintype J']
    (e : J' ≃ I') (f : K' ≃ J') (M : Matrix I J F) (N : Matrix J K F) :
    lane e M * lane f N = lane (f.trans e) (M * N) := by
  simp only [lane, kron_mul, move_move]

lemma lane_mul_apply [Fintype J] [Fintype J']
    (e : J' ≃ I') (M : Matrix I J F) (N : Matrix (J × J') K F) i k :
    (lane e M * N) i k = ∑ j, M i.1 j * N (j, e.symm i.2) k := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, lane_apply, ← Equiv.symm_apply_eq]

lemma lane_move (e : J' ≃ I') (r : J ≃ I) :
    lane e (move F r) = move F (r.prodCongr e) := by
  ext ⟨i,b⟩ ⟨j,c⟩
  simp [lane_apply, move_apply, ite_and]
  split_ifs <;> rfl

end Blk
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
