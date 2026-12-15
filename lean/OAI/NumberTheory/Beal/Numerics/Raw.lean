module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
Raw fractions for the `beal_num` tactic.
-/

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Numerics

/-- Raw fraction. We interpret denominator zero as denominator one,
so proofs of correctness don't need nonzero side conditions. -/
structure Q where
  n : Int
  d : Nat
  deriving Inhabited, Repr, BEq

namespace Q

def den (a : Q) : Nat := a.d.max 1

noncomputable def val (a : Q) : ℝ := a.n / (a.den : ℝ)

theorem den_pos (a : Q) : 0 < a.den :=
  Nat.succ_le_iff.mp (le_max_right ..)

theorem pos (a : Q) : 0 < (a.den : ℝ) := by exact_mod_cast a.den_pos

theorem val_mk (n : Int) (d : Nat) (h : 0 < d) :
    val ⟨n, d⟩ = n / (d : ℝ) := by
  simp [val, den, Nat.max_eq_left (show 1 ≤ d from h)]

def int (n : Int) : Q := ⟨n, 1⟩
def nat (n : Nat) : Q := int n
def zero : Q := nat 0
def one : Q := nat 1

@[simp] theorem val_int (n : Int) : (int n).val = n := by simp [int, val, den]
@[simp] theorem val_nat (n : Nat) : (nat n).val = n := by simp [nat]
@[simp] theorem val_zero : zero.val = 0 := by simp [zero]
@[simp] theorem val_one : one.val = 1 := by simp [one]

variable (a b : Q)

def ble : Bool := a.n * b.den ≤ b.n * a.den

@[simp] theorem ble_spec : a.ble b = true ↔ a.val ≤ b.val := by
  rw [val, val, div_le_div_iff₀ a.pos b.pos, ble, decide_eq_true_eq]
  norm_cast

def min : Q := if a.ble b then a else b
def max : Q := if a.ble b then b else a

@[simp] theorem val_min : (a.min b).val = Min.min a.val b.val := by
  simp only [min, ble_spec]; split <;> simp <;> linarith

@[simp] theorem val_max : (a.max b).val = Max.max a.val b.val := by
  simp only [max, ble_spec]; split <;> simp <;> linarith

def neg : Q := ⟨-a.n, a.den⟩
def add : Q := ⟨a.n*b.den + b.n*a.den, a.den*b.den⟩
def mul : Q := ⟨a.n*b.n, a.den*b.den⟩

@[simp] theorem val_neg : a.neg.val = -a.val := by
  rw [neg, val_mk _ _ a.den_pos, val, Int.cast_neg, neg_div]

@[simp] theorem val_add : (a.add b).val = a.val + b.val := by
  rw [add, val_mk _ _ (Nat.mul_pos a.den_pos b.den_pos), val, val,
    div_add_div _ _ a.pos.ne' b.pos.ne']
  push_cast
  ring

@[simp] theorem val_mul : (a.mul b).val = a.val * b.val := by
  rw [mul, val_mk _ _ (Nat.mul_pos a.den_pos b.den_pos), val, val,
    div_mul_div_comm]
  push_cast
  rfl

def inv : Q :=
  if a.n = 0 then zero
  else ⟨if 0 ≤ a.n then a.den else -(a.den : Int), a.n.natAbs⟩

@[simp] theorem val_inv : a.inv.val = a.val⁻¹ := by
  rw [show a.val = a.n / (a.den : ℝ) from rfl, inv, inv_div]
  split
  next h => simp [h]
  next h =>
    rw [val_mk _ _ (Int.natAbs_pos.mpr h), show (a.n.natAbs : ℝ) = |(a.n : ℝ)| by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]]
    split
    next hn =>
      push_cast
      rw [abs_of_nonneg (by exact_mod_cast hn)]
    next hn =>
      push_cast
      rw [abs_of_nonpos (by exact_mod_cast (not_le.mp hn).le), neg_div_neg_eq]

/-- Power keeping natural exponentiation on unsigned data. -/
def pow (k : Nat) : Q :=
  let c : Int := (a.n.natAbs ^ k : Nat)
  ⟨if a.n < 0 && k % 2 == 1 then -c else c, a.den ^ k⟩

@[simp] theorem val_pow (k : Nat) : (a.pow k).val = a.val ^ k := by
  simp only [pow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  rw [val_mk _ _ (pow_pos a.den_pos k), val, div_pow, Nat.cast_pow (α:=ℝ)]
  congr 1
  by_cases h : a.n < 0
  · have hn : (a.n : ℝ) ≤ 0 := by exact_mod_cast h.le
    simp only [h, true_and, ← Nat.odd_iff]
    split
    next hk =>
      push_cast
      rw [abs_of_nonpos hn, hk.neg_pow, neg_neg]
    next hk =>
      push_cast
      rw [abs_of_nonpos hn, (Nat.not_odd_iff_even.mp hk).neg_pow]
  · have hn : 0 ≤ (a.n : ℝ) := by exact_mod_cast not_lt.mp h
    rw [ite_eq_right (fun hh => h hh.1)]
    push_cast
    rw [abs_of_nonneg hn]

end Q
end OAI.NumberTheory.Beal.Numerics
