module

public import OAI.NumberTheory.Beal.Numerics.Interval
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
Elementary transcendental bounds for `beal_num`.

Compute exp from below by flooring a tangent, then repeatedly
squaring and flooring; this is simple and runs on natural number
primitives. For log we verify guesses using exp.
-/

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Numerics

open Real

namespace Q

/-- Fixed-point squaring. -/
def step (d n : Nat) : Nat := Nat.div (Nat.mul n n) d

/-- Iterates fixed-point squaring. -/
def sqs (d n : Nat) : Nat → Nat
  | 0 => n
  | k+1 => step d (sqs d n k)

theorem step_le {d n : Nat} (hd : 0 < d) :
    (step d n : ℝ) / d ≤ ((n : ℝ) / d)^2 := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have : (step d n : ℝ) * d ≤ (n : ℝ) * n := by
    exact_mod_cast Nat.div_mul_le_self (n*n) d
  field_simp
  simpa only [sq] using this

theorem sqs_le {d n : Nat} {x : ℝ} (hd : 0 < d)
    (h : (n : ℝ) / d ≤ exp x) (k : Nat) :
    (sqs d n k : ℝ) / d ≤ exp (x * 2^k) := by
  induction k with
  | zero => simpa [sqs]
  | succ k ih =>
    rw [sqs, pow_succ, ← mul_assoc, mul_two, exp_add, ← sq]
    exact (step_le hd).trans (pow_le_pow_left₀ (by positivity) ih _)

def floorScaled (a : Q) (d : Nat) : Nat := a.n.toNat * d / a.den

theorem floorScaled_le (a : Q) {d : Nat} (hd : 0 < d) :
    (a.floorScaled d : ℝ) / d ≤ Max.max a.val 0 := by
  by_cases hn : 0 ≤ a.n
  · apply le_max_of_le_left
    rw [val, div_le_div_iff₀ (by positivity) a.pos]
    have h : (a.floorScaled d : ℝ) * a.den ≤ (a.n.toNat : ℝ) * d := by
      exact_mod_cast Nat.div_mul_le_self (a.n.toNat * d) a.den
    rwa [← Int.cast_natCast (R:=ℝ) a.n.toNat, Int.toNat_of_nonneg hn] at h
  · simp [floorScaled, Int.toNat_of_nonpos (not_le.mp hn).le]

def tangent (a : Q) (k : Nat) : Q :=
  (a.mul (nat (2^k)).inv).add one

def expLower (a : Q) (k prec : Nat) : Q :=
  let d := prec+1
  ⟨sqs d ((a.tangent k).floorScaled d) k, d⟩

theorem expLower_le (a : Q) (k prec : Nat) :
    (a.expLower k prec).val ≤ exp a.val := by
  have hd := Nat.succ_pos prec
  rw [expLower, val_mk _ _ hd, Int.cast_natCast]
  have hl : ((a.tangent k).floorScaled (prec+1) : ℝ) / (prec+1 : Nat) ≤
      exp (a.val / 2^k) := by
    refine (floorScaled_le _ hd).trans (max_le ?_ (exp_pos _).le)
    simpa [tangent,div_eq_mul_inv] using add_one_le_exp (a.val / 2^k)
  simpa only [div_mul_cancel₀ _ (by positivity : (2:ℝ)^k ≠ 0)] using sqs_le hd hl k

end Q

variable {a : I} {x : ℝ}

def I.exp (a : I) (k p : Nat) : I :=
  ⟨a.l.expLower k p, (a.u.neg.expLower k p).inv⟩

def I.expOK (a : I) (k p : Nat) : Bool :=
  Q.zero.lt (a.u.neg.expLower k p)

theorem P.exp (hx : P x a) (k p : Nat) (h : a.expOK k p = true) :
    P (Real.exp x) (a.exp k p) := by
  simp only [P,I.exp,Q.val_inv]
  refine ⟨(Q.expLower_le ..).trans (exp_le_exp.mpr hx.1), ?_⟩
  simp only [I.expOK,Q.lt_spec,Q.val_zero] at h
  have hh := inv_anti₀ h (Q.expLower_le ..)
  rw [Q.val_neg, exp_neg, inv_inv] at hh
  exact (exp_le_exp.mpr hx.2).trans hh

def I.logOK (a : I) (k p : Nat) (b : I) : Bool :=
  Q.zero.lt a.l &&
  Q.one.ble ((b.l.neg.expLower k p).mul a.l) &&
  a.u.ble (b.u.expLower k p)

theorem P.log (hx : P x a) (k p : Nat) (b : I) (h : a.logOK k p b = true) :
    P (Real.log x) b := by
  simp only [I.logOK,Bool.and_eq_true,Q.lt_spec,Q.ble_spec,Q.val_zero,Q.val_one,Q.val_mul] at h
  rcases h with ⟨⟨ha,h₁⟩,h₂⟩
  have hp := ha.trans_le hx.1
  rw [P, le_log_iff_exp_le hp, log_le_iff_le_exp hp]
  refine ⟨?_, hx.2.trans (h₂.trans (Q.expLower_le ..))⟩
  have hh := h₁.trans (mul_le_mul (Q.expLower_le ..) hx.1 ha.le (exp_pos _).le)
  rw [Q.val_neg, exp_neg, ← div_eq_inv_mul, one_le_div (exp_pos _)] at hh
  exact hh

def I.sqrtOK (a b : I) : Bool :=
  (b.l.pow 2).ble (Q.zero.max a.l) &&
  Q.zero.ble b.u && a.u.ble (b.u.pow 2)

theorem P.sqrt (hx : P x a) (b : I) (h : a.sqrtOK b = true) :
    P (Real.sqrt x) b := by
  simp only [I.sqrtOK,Bool.and_eq_true,Q.ble_spec,Q.val_pow,Q.val_max,Q.val_zero] at h
  rcases h with ⟨⟨hl,h₀⟩,hu⟩
  refine ⟨?_, (Real.sqrt_le_iff).mpr ⟨h₀,hx.2.trans hu⟩⟩
  rcases le_max_iff.mp hl with h|h
  · exact le_trans (by nlinarith only [h] : b.l.val ≤ 0) (sqrt_nonneg _)
  · exact Real.le_sqrt_of_sq_le (h.trans hx.1)

theorem P.rpow (hx : P x a) (y : ℝ) (b : I)
    (h : Q.zero.lt a.l = true) (hh : P (Real.exp (Real.log x * y)) b) :
    P (x ^ y) b := by
  simp only [Q.lt_spec,Q.val_zero] at h
  rwa [Real.rpow_def_of_pos (h.trans_le hx.1)]

end OAI.NumberTheory.Beal.Numerics
