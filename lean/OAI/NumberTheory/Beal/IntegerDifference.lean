module

public import Mathlib.Algebra.Ring.Int.Defs

import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring

/-!
# Raw signed integers for kernel checkers

Represent an integer as a pair of naturals, denoting the difference. Arithmetic
is expressed as circuits of primitive operations (see also `OAI.NumberTheory.Beal.Tactic.InlineNat`).

Shared by the Edwards and Klein arguments.
-/

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal

/-- Integer as difference (not normalized). -/
structure Diff where
  p : ℕ
  n : ℕ

namespace Diff

def nat (n : ℕ) : Diff := ⟨n,0⟩

instance : Zero Diff := ⟨nat 0⟩
instance : Neg Diff := ⟨fun a => ⟨a.n, a.p⟩⟩
instance : Add Diff := ⟨fun a b => ⟨a.p+b.p, a.n+b.n⟩⟩
instance : Sub Diff := ⟨fun a b => a + -b⟩
instance : SMul ℕ Diff := ⟨fun k a => ⟨k*a.p, k*a.n⟩⟩
instance : Mul Diff := ⟨fun a b =>
  ⟨a.p*b.p+a.n*b.n, a.p*b.n+a.n*b.p⟩⟩

def pos (a : Diff) : ℕ := a.p - a.n
def neg (a : Diff) : ℕ := a.n - a.p
def mag (a : Diff) : ℕ := a.pos + a.neg

instance : Pow Diff ℕ := ⟨fun a k => ⟨a.mag ^ k, 2*(k%2) * a.neg^k⟩⟩

/-- Division when exact. -/
def quot (a b : Diff) : Diff :=
  let t := a*b
  let d := b.mag^2
  ⟨t.pos / d, t.neg / d⟩

instance : NatCast Diff := ⟨nat⟩
instance : One Diff := ⟨nat 1⟩
instance : IntCast Diff := ⟨fun x => ⟨x.toNat, (-x).toNat⟩⟩

def equal (a b : Diff) : Bool := a.p + b.n == a.n + b.p

def val (a : Diff) : ℤ := a.p - (a.n : ℤ)

lemma val_mk (p n : ℕ) : val ⟨p,n⟩ = (p:ℤ) - n := rfl

lemma val_nat (n : ℕ) : (nat n).val = n := by simp [nat, val]

lemma pos_eq (a : Diff) : a.pos = a.val.toNat := by unfold pos val; omega

lemma neg_eq (a : Diff) : a.neg = (-a.val).toNat := by unfold neg val; omega

lemma mag_eq (a : Diff) : a.mag = a.val.natAbs := by rw [mag,pos_eq,neg_eq]; omega

lemma val_pow (a : Diff) (k : ℕ) : (a^k).val = a.val ^ k := by
  change ((a.mag^k : ℕ):ℤ) - ((2*(k%2) * a.neg^k : ℕ):ℤ) = _
  rw [mag_eq, neg_eq, Nat.cast_pow, Int.natCast_natAbs]
  rcases Nat.even_or_odd k with h | h
  · simp [Nat.even_iff.mp h, h.pow_abs]
  · rw [Nat.odd_iff.mp h, mul_one, Nat.cast_mul, Nat.cast_pow]
    rcases le_total 0 a.val with ha | ha
    · simp [abs_of_nonneg ha, Int.toNat_of_nonpos (neg_nonpos.mpr ha), show k ≠ 0 by have := Nat.odd_iff.mp h; omega]
    · rw [abs_of_nonpos ha, Int.toNat_of_nonneg (neg_nonneg.mpr ha), h.neg_pow]
      push_cast
      ring

lemma val_zero : val 0 = 0 := rfl
lemma val_one : val 1 = 1 := rfl
lemma val_natCast (n : ℕ) : val n = n := val_nat n

lemma val_intCast (x : ℤ) : val x = x := by
  change (x.toNat : ℤ) - (-x).toNat = x
  omega

lemma val_neg (x : Diff) : (-x).val = -x.val := by
  change val ⟨x.n,x.p⟩ = _
  simp [val]

lemma val_add (x y : Diff) : (x+y).val = x.val + y.val := by
  change val ⟨x.p+y.p,x.n+y.n⟩ = _
  simp only [val,Nat.cast_add]
  omega

lemma val_sub (x y : Diff) : (x-y).val = x.val - y.val := by
  change (x + -y).val = _
  rw [val_add,val_neg,sub_eq_add_neg]

lemma val_mul (x y : Diff) : (x*y).val = x.val * y.val := by
  change val ⟨x.p*y.p+x.n*y.n,x.p*y.n+x.n*y.p⟩ = _
  simp only [val,Nat.cast_add,Nat.cast_mul]
  ring

lemma val_smul (k : ℕ) (x : Diff) : (k • x).val = k • x.val := by
  change val ⟨k*x.p,k*x.n⟩ = _
  simp [val,mul_sub]

lemma equal_iff (a b : Diff) : a.equal b = true ↔ a.val = b.val := by
  rw [equal, beq_iff_eq, val, val]
  omega

lemma part_div (x : ℤ) {d : ℕ} (hd : 0 < d) :
    (x*d).toNat / d = x.toNat := by
  have dn : 0 ≤ (d:ℤ) := by omega
  rcases le_total 0 x with hx | hx
  · rw [Int.toNat_mul hx dn, Int.toNat_natCast, Nat.mul_div_cancel _ hd]
  · rw [Int.toNat_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hx dn),
      Nat.zero_div, Int.toNat_of_nonpos hx]

lemma val_quot {a b : Diff} {x : ℤ} (hb : b.val ≠ 0) (h : a.val = b.val * x) :
    (a.quot b).val = x := by
  have he : (a*b).val = x * ((b.mag^2 : ℕ):ℤ) := by
    rw [val_mul,h,mag_eq,Nat.cast_pow,Int.natAbs_sq]
    ring
  have hd : 0 < b.mag^2 := pow_pos (by rwa [mag_eq, Int.natAbs_pos]) _
  simp only [quot, val_mk, pos_eq, neg_eq, he, ← neg_mul, part_div _ hd]
  omega

end Diff

end OAI.NumberTheory.Beal
