/-
The original formalization records similarities to the sources cited below.
Their notices are reproduced here.

Mathlib.LinearAlgebra.Matrix.Trace
Copyright (c) 2019 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Patrick Massot, Casper Putz, Anne Baanen
-/

module

public import OAI.AlgebraicGeometry.ZilberPink.Period.Tensor

/-!
# Lie action on an expression

Provides the combinatorial identities for `lieAction` and `cross`.
In other files we relate to Lie and differential actions.

the formulas are as in the tensor connection form for iterated periods.
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Period

open OAI.NumberTheory.Transcendence.Groups Matrix
open scoped Kronecker

section Cross

variable {a b : Type} [DecidableEq a] [DecidableEq b]

theorem cross_eq {R : Type*} [Ring R] (A : Matrix a a R) (B : Matrix b b R) :
    cross A B = A ⊗ₖ 1 + 1 ⊗ₖ B := by
  ext
  simp [cross, one_apply]

variable {R S : Type*} [AddCommGroup R] [AddCommGroup S]

theorem cross_map (A : Matrix a a R) (B : Matrix b b R)
    {F : Type*} [FunLike F R S] [AddMonoidHomClass F R S] (f : F) :
    (cross A B).map f = cross (A.map f) (B.map f) := by
  ext
  simp only [map_apply, cross, of_apply, map_add]
  split_ifs <;> simp

theorem cross_zero : cross (0 : Matrix a a R) (0 : Matrix b b R) = 0 := by
  ext; simp [cross]

theorem cross_add (A C : Matrix a a R) (B D : Matrix b b R) :
    cross (A+C) (B+D) = cross A B + cross C D := by
  ext
  simp only [cross, of_apply, Matrix.add_apply]
  split_ifs
  · exact add_add_add_comm ..
  all_goals simp only [zero_add, add_zero]

end Cross

variable {n : Type} [DecidableEq n] [Fintype n]
variable {R S : Type*} [AddCommGroup R] [AddCommGroup S]

section Rec

variable (e f : TensorExpr) (A : Matrix n n R)

theorem lieAction_x : lieAction .x A = A := rfl
theorem lieAction_one : lieAction .one A = 0 := rfl
theorem lieAction_plus : lieAction (.plus e f) A = fromBlocks (lieAction e A) 0 0 (lieAction f A) := rfl
theorem lieAction_tens : lieAction (.tens e f) A = cross (lieAction e A) (lieAction f A) := rfl
theorem lieAction_dual : lieAction (.dual e) A = -(lieAction e A)ᵀ := rfl

end Rec

variable (e : TensorExpr)

theorem lieAction_map (A : Matrix n n R)
    {F : Type*} [FunLike F R S] [AddMonoidHomClass F R S] (f : F) :
    (lieAction e A).map f = lieAction e (A.map f) := by
  induction e with
  | x => rfl
  | one => exact Matrix.map_zero _ (_root_.map_zero f)
  | plus e g ih jh =>
    rw [lieAction_plus, lieAction_plus, fromBlocks_map, ih, jh,
      Matrix.map_zero _ (_root_.map_zero f), Matrix.map_zero _ (_root_.map_zero f)]
  | tens e g ih jh => rw [lieAction_tens, lieAction_tens, cross_map, ih, jh]
  | dual e ih => rw [lieAction_dual, lieAction_dual, Matrix.map_neg _ (_root_.map_neg f), transpose_map, ih]

theorem lieAction_add (A B : Matrix n n R) : lieAction e (A+B) = lieAction e A + lieAction e B := by
  induction e with
  | x => rfl
  | one => rw [lieAction_one, lieAction_one, lieAction_one, add_zero]
  | plus e f ih jh =>
    rw [lieAction_plus, lieAction_plus, lieAction_plus, fromBlocks_add, add_zero, add_zero, ih, jh]
  | tens e f ih jh => rw [lieAction_tens, lieAction_tens, lieAction_tens, ih, jh, cross_add]
  | dual e ih => rw [lieAction_dual, lieAction_dual, lieAction_dual, ih, transpose_add, neg_add]

theorem lieAction_zero : lieAction e (0 : Matrix n n R) = 0 := by
  apply add_left_cancel (a := lieAction e 0)
  rw [← lieAction_add, add_zero, add_zero]

theorem lieAction_neg (A : Matrix n n R) : lieAction e (-A) = -lieAction e A := by
  apply add_left_cancel (a := lieAction e A)
  rw [← lieAction_add, add_neg_cancel, lieAction_zero, add_neg_cancel]

theorem lieAction_smul {k : Type*} [DistribSMul k R] (z : k) (A : Matrix n n R) :
    lieAction e (z • A) = z • lieAction e A :=
  (lieAction_map e A (DistribSMul.toAddMonoidHom R z)).symm

theorem lieAction_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix n n R) :
    lieAction e (∑ i ∈ s, f i) = ∑ i ∈ s, lieAction e (f i) :=
  map_sum (AddMonoidHom.mk' (lieAction (n := n) (R := R) e) (lieAction_add e)) f s

@[expose]
def tensorLieAction (k : Type*) [Semiring k] [Module k R] :
    Matrix n n R →ₗ[k] Matrix (e.idx n) (e.idx n) R where
  toFun := lieAction e
  map_add' := lieAction_add e
  map_smul' := lieAction_smul e

end OAI.AlgebraicGeometry.ZilberPink.Period
