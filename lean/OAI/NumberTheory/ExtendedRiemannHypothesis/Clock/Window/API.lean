module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic

/-!
# Clock letters and correction matrix interface

This file defines the abstract `Criterion` encapsulating the tag-verification property of the
clock correction circuit. At this interface we evaluate in a ring of matrices indexed by
the cells of a single job, abstracting away the geometric meaning of the cells: they are
simply a finite type `C`, equipped with a "time" function `t : C → ℝ`.
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

/-- The alphabet used by one job. `B` indexes the number of chunks. -/
inductive Letter (B : ℕ)
  | bit
  | low (j : Fin B)
  | pad (j : Fin B)
  deriving DecidableEq

namespace Letter

variable {B : ℕ}

/-- Degree contributed to the denominator. -/
@[simp]
def scaled : Letter B → ℕ
  | bit => 0
  | low _ | pad _ => 1

/-- Degree contributed to the numerator width bound. -/
@[simp]
def cost : Letter B → ℕ
  | bit | pad _ => 0
  | low _ => 1

/-- Whether this letter is one of the pads. -/
def isPad (x : Letter B) : Prop :=
  ∃ j, x = pad j

/-- The alphabet is an optional choice of one of the two non-bit letter types with chunk. -/
def equiv (B : ℕ) : Letter B ≃ Option (Fin B ⊕ Fin B) where
  toFun
    | bit => none
    | low j => some (.inl j)
    | pad j => some (.inr j)
  invFun
    | none => bit
    | some (.inl j) => low j
    | some (.inr j) => pad j
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | (_ | _)) <;> rfl

instance : Fintype (Letter B) := Fintype.ofEquiv _ (equiv B).symm

@[simp]
theorem card (B : ℕ) : Fintype.card (Letter B) = 2 * B + 1 := by
  simp [Fintype.card_congr (equiv B), two_mul]

end Letter

noncomputable section

variable {C R : Type*} [Ring R] {B : ℕ}

open Classical in
/-- Keep just the selected blocks (row = destination cell, column = source cell). -/
def mask (p : C → C → Prop) : Matrix C C R →+ Matrix C C R where
  toFun M := Matrix.of fun i j => if p i j then M i j else 0
  map_zero' := by ext; simp
  map_add' := by intro M N; ext; simp; split <;> simp

open Classical in
theorem mask_apply (p : C → C → Prop) (M : Matrix C C R) (i j : C) :
    mask p M i j = if p i j then M i j else 0 :=
  rfl

variable [Fintype C] [DecidableEq C]

/-- Subgroups of matrices graded by two natural numbers, amounting to an abstract path
calculus. They replace having to use concrete sequences of blocks as paths. Think of
`grade d c` as matrices of path degree ≤ d with at least c credits (tags). -/
structure Pot (C R : Type*) [Ring R] [Fintype C] [DecidableEq C] where
  grade : ℕ → ℕ → AddSubgroup (Matrix C C R)
  mono {d e c g : ℕ} : d ≤ e → g ≤ c → grade d c ≤ grade e g
  one_mem : 1 ∈ grade 0 0
  mul_mem {d e c g : ℕ} {x y : Matrix C C R} :
    x ∈ grade d c → y ∈ grade e g → x * y ∈ grade (d + e) (c + g)
  mask_mem {d c : ℕ} (p : C → C → Prop) {x : Matrix C C R} :
    x ∈ grade d c → mask p x ∈ grade d c

/-- Input assumptions on letter matrices for the tag calculation.

One chunk's low letter is split into two side pieces and a middle piece. Middle has positive
credit; a side piece has full credit `m` after masking to keep just the blocks that don't
move to the expected side. The set `pool` serves only to witness pairwise commutation. -/
structure WindowTest (t : C → ℝ) (a b : ℝ) (m : ℕ) (T : Letter B → Matrix C C R)
    (p : Pot C R) where
  chunk : Fin B
  lo : Matrix C C R
  mid : Matrix C C R
  hi : Matrix C C R
  pool : Set (Matrix C C R)
  commute {x y} : x ∈ pool → y ∈ pool → Commute x y
  letter_pool x : T x ∈ pool
  lo_pool : lo ∈ pool
  mid_pool : mid ∈ pool
  hi_pool : hi ∈ pool
  idem : T .bit * T .bit = T .bit
  low_sub_pad j : T (.low j) - T (.pad j) = T .bit
  split : lo + mid + hi = T (.low chunk)
  letter_mem x : T x ∈ p.grade 1 0
  lo_mem : lo ∈ p.grade 1 0
  mid_mem : mid ∈ p.grade 1 1
  hi_mem : hi ∈ p.grade 1 0
  lo_mask_mem : mask (fun i j => a ≤ t i - t j) lo ∈ p.grade 1 m
  hi_mask_mem : mask (fun i j => t i - t j < b) hi ∈ p.grade 1 m

/-- In each window test, the difference between the bit and the correction is a tagged part
(full credit `m`) plus a slow part (all nonzero blocks have small displacement), both of
bounded degree. Here `[a,b)` is the single window used. -/
def Criterion (t : C → ℝ) (a b : ℝ) (m k : ℕ) (T : Letter B → Matrix C C R)
    (corr : Matrix C C R) : Prop :=
  ∀ (p : Pot C R), WindowTest t a b m T p →
    ∃ x ∈ p.grade (2*k) m, ∃ y ∈ p.grade (2*k) 0,
      T .bit - corr = x + y ∧ ∀ i j : C, y i j ≠ 0 → t i - t j < 2 * k * a

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
