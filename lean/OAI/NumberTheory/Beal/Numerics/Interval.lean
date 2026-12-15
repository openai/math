module

public import OAI.NumberTheory.Beal.Numerics.Raw

/-!
Interval rules for `beal_num`.
-/

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Numerics

structure I where
  l : Q
  u : Q
  deriving Inhabited, Repr

/-- Certified interval. -/
def P (x : ℝ) (a : I) : Prop := a.l.val ≤ x ∧ x ≤ a.u.val

def Q.lt (a b : Q) : Bool := ! b.ble a

@[simp] theorem Q.lt_spec (a b : Q) : a.lt b = true ↔ a.val < b.val := by
  simp only [lt, Bool.not_eq_true', ← Bool.not_eq_true, Q.ble_spec, not_le]

namespace I

variable (a b : I)

def exact (q : Q) : I := ⟨q,q⟩

def neg : I := ⟨a.u.neg, a.l.neg⟩
def min : I := ⟨a.l.min b.l, a.u.min b.u⟩
def max : I := ⟨a.l.max b.l, a.u.max b.u⟩
def abs : I := (exact Q.zero).max (a.max a.neg)
def add : I := ⟨a.l.add b.l, a.u.add b.u⟩
def sub : I := a.add b.neg

def scale (q : Q) : I :=
  if Q.zero.ble q then ⟨a.l.mul q, a.u.mul q⟩
  else ⟨a.u.mul q, a.l.mul q⟩

def hull : I := ⟨a.l.min b.l, a.u.max b.u⟩
def mul : I := (a.scale b.l).hull (a.scale b.u)

/-- Inversion allowed when interval avoids zero. -/
def away : Bool := Q.zero.lt a.l || a.u.lt Q.zero
def inv : I := ⟨a.u.inv, a.l.inv⟩
def div : I := a.mul b.inv

def pow (n : Nat) : I :=
  let c := if n%2 == 1 then a else a.abs
  ⟨c.l.pow n, c.u.pow n⟩

end I

variable {x y : ℝ} {a b : I}

theorem P.neg (hx : P x a) : P (-x) a.neg := by
  simpa [P,I.neg] using And.intro hx.2 hx.1

theorem P.add (hx : P x a) (hy : P y b) : P (x+y) (a.add b) := by
  simp only [P,I.add,Q.val_add]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

theorem P.sub (hx : P x a) (hy : P y b) : P (x-y) (a.sub b) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem P.min (hx : P x a) (hy : P y b) : P (min x y) (a.min b) := by
  simp only [P,I.min,Q.val_min]
  exact ⟨min_le_min hx.1 hy.1, min_le_min hx.2 hy.2⟩

theorem P.max (hx : P x a) (hy : P y b) : P (max x y) (a.max b) := by
  simp only [P,I.max,Q.val_max]
  exact ⟨max_le_max hx.1 hy.1, max_le_max hx.2 hy.2⟩

theorem P.zero : P 0 (I.exact Q.zero) := by simp [P,I.exact]

theorem P.abs (hx : P x a) : P |x| a.abs := by
  rw [← max_eq_right (abs_nonneg x), abs_eq_max_neg]
  exact P.zero.max (hx.max hx.neg)

theorem P.pow (hx : P x a) (n : Nat) : P (x^n) (a.pow n) := by
  simp only [I.pow, beq_iff_eq, ← Nat.odd_iff, P, Q.val_pow]
  split
  next h => exact ⟨h.pow_le_pow.mpr hx.1, h.pow_le_pow.mpr hx.2⟩
  next h =>
    rw [← (Nat.not_odd_iff_even.mp h).pow_abs x]
    have hl : 0 ≤ a.abs.l.val := by simp [I.abs,I.max,I.exact]
    exact ⟨pow_le_pow_left₀ hl hx.abs.1 _, pow_le_pow_left₀ (abs_nonneg x) hx.abs.2 _⟩

private theorem P.scale (hx : P x a) (q : Q) : P (x*q.val) (a.scale q) := by
  simp only [I.scale,Q.ble_spec,Q.val_zero]
  split
  next h =>
    simp only [P,Q.val_mul]
    exact ⟨mul_le_mul_of_nonneg_right hx.1 h, mul_le_mul_of_nonneg_right hx.2 h⟩
  next h =>
    simp only [P,Q.val_mul]
    have h' := (not_le.mp h).le
    exact ⟨mul_le_mul_of_nonpos_right hx.2 h', mul_le_mul_of_nonpos_right hx.1 h'⟩

theorem P.mul (hx : P x a) (hy : P y b) : P (x*y) (a.mul b) := by
  simp only [P,I.mul,I.hull,Q.val_min,Q.val_max]
  have hl := hx.scale b.l
  have hu := hx.scale b.u
  rcases le_total 0 x with h|h
  · exact ⟨(min_le_left ..).trans (hl.1.trans (mul_le_mul_of_nonneg_left hy.1 h)),
      (mul_le_mul_of_nonneg_left hy.2 h).trans (hu.2.trans (le_max_right ..))⟩
  · exact ⟨(min_le_right ..).trans (hu.1.trans (mul_le_mul_of_nonpos_left hy.2 h)),
      (mul_le_mul_of_nonpos_left hy.1 h).trans (hl.2.trans (le_max_left ..))⟩

theorem P.inv (hx : P x a) (h : a.away = true) : P x⁻¹ a.inv := by
  simp only [P,I.inv,Q.val_inv]
  simp only [I.away,Bool.or_eq_true,Q.lt_spec,Q.val_zero] at h
  rcases h with h|h
  · exact ⟨inv_anti₀ (h.trans_le hx.1) hx.2, inv_anti₀ h hx.1⟩
  · have hx' := hx.2.trans_lt h
    exact ⟨(inv_le_inv_of_neg h hx').mpr hx.2,
      (inv_le_inv_of_neg hx' (hx.1.trans_lt hx')).mpr hx.1⟩

theorem P.div (hx : P x a) (hy : P y b) (h : b.away = true) : P (x/y) (a.div b) := by
  rw [div_eq_mul_inv]
  exact hx.mul (hy.inv h)

theorem P.one : P 1 (I.exact Q.one) := by simp [P,I.exact]

theorem P.natCast (n : Nat) : P n (I.exact (Q.nat n)) := by simp [P,I.exact]

theorem P.intCast (n : Int) : P n (I.exact (Q.int n)) := by simp [P,I.exact]

def Q.sci (n : Nat) (s : Bool) (e : Nat) : Q :=
  if s then ⟨n, 10^e⟩ else Q.nat (n*10^e)

theorem P.sci (n : Nat) (s : Bool) (e : Nat) :
    P (OfScientific.ofScientific n s e) (I.exact (Q.sci n s e)) := by
  rw [NNRatCast.ofScientific_eq_ite]
  simp only [P,I.exact,Q.sci]
  split
  · rw [Q.val_mk _ _ (by positivity), NNRat.cast_divNat]
    simp
  · simp

theorem P.le (hx : P x a) (hy : P y b) (h : a.u.ble b.l = true) : x ≤ y :=
  hx.2.trans (((Q.ble_spec ..).mp h).trans hy.1)

theorem P.lt (hx : P x a) (hy : P y b) (h : a.u.lt b.l = true) : x < y :=
  hx.2.trans_lt (((Q.lt_spec ..).mp h).trans_le hy.1)

end OAI.NumberTheory.Beal.Numerics
