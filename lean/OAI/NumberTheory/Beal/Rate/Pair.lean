module

import Mathlib.Algebra.Order.Floor.Semifield
public import OAI.NumberTheory.Beal.Rate.Upper

/-! Internal interval arithmetic lemmas for the rates tactic. -/

@[expose] public section

namespace OAI.NumberTheory.Beal.Rate.Ladder

open Real

/-- Lower and upper bounds, lower encoded by bounding the negative. -/
structure Box where
  l : U
  u : U
  deriving BEq, Repr, Inhabited

namespace Box

def any : Box := ⟨.any, .any⟩
def rung (i : ℤ) : Box := ⟨.neg i, .pos i⟩
def zero : Box := ⟨.zero, .zero⟩
def one : Box := rung 0

def nn : Box := ⟨.zero, .any⟩

def inter (a b : Box) : Box := ⟨a.l.min b.l, a.u.min b.u⟩
def above (a : Box) : Box := ⟨a.l, .any⟩
def below (a : Box) : Box := ⟨.any, a.u⟩

def le (a b : Box) : Bool := a.u.nonpos b.l
def lt (a b : Box) : Bool := (a.u.add b.l).negative

def neg (a : Box) : Box := ⟨a.u, a.l⟩
def add (a b : Box) : Box := ⟨a.l.add b.l, a.u.add b.u⟩
def sub (a b : Box) : Box := add a (neg b)
def mul (a b : Box) : Box :=
  ⟨U.mul a.l a.u b.u b.l, U.mul a.l a.u b.l b.u⟩
def inv (a : Box) : Box :=
  ⟨U.inv a.u a.l, U.inv a.l a.u⟩
def div (a b : Box) : Box := mul a (inv b)

def max (a b : Box) : Box := ⟨a.l.min b.l, a.u.max b.u⟩
def min (a b : Box) : Box := ⟨a.l.max b.l, a.u.min b.u⟩
def abs (a : Box) : Box := (a.max a.neg).inter nn
def sq (a : Box) : Box := (a.mul a).inter nn

def exp (a : Box) : Box := ⟨a.l.expL, a.u.expU⟩
def logNN (a : Box) : Box := ⟨U.logL a.l a.u, U.logU a.l a.u⟩
def log (a : Box) : Box := logNN a.abs
def sqrt (a : Box) : Box := ⟨a.l.sqrtL, a.u.sqrtU⟩

end Box

/-- Denotation. -/
def Fits (s : Rate) (x : ℝ) (a : Box) : Prop :=
  a.l.B s (-x) ∧ a.u.B s x

-- Parameter order here fixed for direct proof term construction.
namespace Fits

variable (s : Rate)

theorem any (x) : Fits s x .any := ⟨trivial, trivial⟩
theorem zero : Fits s 0 .zero := ⟨(neg_zero (G := ℝ)).le, le_rfl⟩

theorem rung (i) : Fits s (L s i) (.rung i) := ⟨le_rfl, le_rfl⟩
theorem one : Fits s 1 .one := by rw [← L_zero s]; exact rung ..

theorem nn (x) (h : 0 ≤ x) : Fits s x .nn := ⟨neg_nonpos.mpr h, trivial⟩

variable {s}

theorem inter {x a b} (ha : Fits s x a) (hb : Fits s x b) :
    Fits s x (a.inter b) :=
  ⟨ha.1.min_same hb.1, ha.2.min_same hb.2⟩

theorem above {x y a} (hx : Fits s x a) (h : x ≤ y) :
    Fits s y a.above :=
  ⟨hx.1.mono (neg_le_neg h), trivial⟩

theorem below {x y a} (hy : Fits s y a) (h : x ≤ y) :
    Fits s x a.below :=
  ⟨trivial, hy.2.mono h⟩

theorem le {x y a b} (hx : Fits s x a) (hy : Fits s y b)
    (h : a.le b) : x ≤ y := hx.2.nonpos hy.1 h

theorem lt {x y a b} (hx : Fits s x a) (hy : Fits s y b)
    (h : a.lt b) : x < y :=
  sub_neg.mp ((hx.2.add hy.1).negative h)

theorem neg {x a} (hx : Fits s x a) :
    Fits s (-x) a.neg :=
  ⟨by rw [neg_neg]; exact hx.2, hx.1⟩

theorem add {x y a b} (hx : Fits s x a) (hy : Fits s y b) :
    Fits s (x+y) (a.add b) :=
  ⟨by rw [neg_add]; exact hx.1.add hy.1, hx.2.add hy.2⟩

theorem sub {x y a b} (hx : Fits s x a) (hy : Fits s y b) :
    Fits s (x-y) (a.sub b) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem mul {x y a b} (hx : Fits s x a) (hy : Fits s y b) :
    Fits s (x*y) (a.mul b) :=
  ⟨by rw [← mul_neg]; exact U.mul_B hx.1 hx.2 hy.neg.1 hy.neg.2,
   U.mul_B hx.1 hx.2 hy.1 hy.2⟩

theorem inv {x a} (hx : Fits s x a) :
    Fits s x⁻¹ a.inv :=
  ⟨by rw [← inv_neg]; exact U.inv_B hx.neg.1 hx.neg.2,
   U.inv_B hx.1 hx.2⟩

theorem div {x y a b} (hx : Fits s x a) (hy : Fits s y b) :
    Fits s (x/y) (a.div b) := by
  rw [div_eq_mul_inv]
  exact hx.mul hy.inv

theorem max {x y a b} (hx : Fits s x a) (hy : Fits s y b) :
    Fits s (max x y) (a.max b) := by
  refine ⟨(hx.1.mono (neg_le_neg (le_max_left x y))).min_same
    (hy.1.mono (neg_le_neg (le_max_right ..))), ?_⟩
  rcases le_total x y with h|h
  · rw [max_eq_right h]
    exact hy.2.max_right
  · rw [max_eq_left h]
    exact hx.2.max_left

theorem min {x y a b} (hx : Fits s x a) (hy : Fits s y b) :
    Fits s (min x y) (a.min b) := by
  have h := (hx.neg.max hy.neg).neg
  rw [neg_sup, neg_neg, neg_neg] at h
  exact h

theorem abs {x a} (hx : Fits s x a) :
    Fits s |x| a.abs :=
  (hx.max hx.neg).inter (nn _ _ (abs_nonneg x))

theorem sq {x a} (hx : Fits s x a) :
    Fits s (x^2) a.sq :=
  inter (by rw [pow_two]; exact hx.mul hx) (nn _ _ (sq_nonneg x))

theorem exp {x a} (hx : Fits s x a) :
    Fits s (exp x) a.exp :=
  ⟨hx.1.expL, hx.2.expU⟩

theorem logNN {x a} (hx : Fits s x a) (h : 0 ≤ x) :
    Fits s (log x) a.logNN :=
  ⟨U.logL_B h hx.1 hx.2, U.logU_B h hx.1 hx.2⟩

theorem log {x a} (hx : Fits s x a) :
    Fits s (log x) a.log := by
  rw [← log_abs]
  exact hx.abs.logNN (abs_nonneg _)

theorem sqrt {x a} (hx : Fits s x a) :
    Fits s (√x) a.sqrt :=
  ⟨hx.1.sqrtL, hx.2.sqrtU⟩

theorem neg_back {x a} (hx : Fits s (-x) a) :
    Fits s x a.neg := by
  simpa only [neg_neg] using hx.neg

theorem abs_back {x a} (hx : Fits s |x| a) :
    Fits s x ⟨a.u, a.u⟩ :=
  ⟨hx.2.mono (neg_le_abs _), hx.2.mono (le_abs_self _)⟩

theorem exp_back {x a} (hx : Fits s (Real.exp x) a) :
    Fits s x a.log := by
  simpa only [log_exp] using hx.log

theorem inv_back {x a} (hx : Fits s x⁻¹ a) :
    Fits s x a.inv := by
  simpa only [inv_inv] using hx.inv

theorem log_back {x a} (hx : Fits s (Real.log x) a) :
    Fits s x ⟨a.exp.u, a.exp.u⟩ := by
  have h : |x| ≤ Real.exp (Real.log x) := by
    by_cases hx0 : x = 0
    · simpa only [hx0, abs_zero] using (exp_pos (Real.log 0)).le
    rw [Real.exp_log_eq_abs hx0]
  exact ⟨hx.exp.2.mono ((neg_le_abs x).trans h),
    hx.exp.2.mono ((le_abs_self x).trans h)⟩

-- Binary exponentiation for powers with a constant exponent.
theorem pow_zero (s : Rate) (x : ℝ) : Fits s (x ^ 0) .one := by
  rw [_root_.pow_zero]; exact one _

theorem pow_one {x a} (hx : Fits s x a) : Fits s (x ^ 1) a := by
  rw [_root_.pow_one]; exact hx

theorem pow_double {x k a} (h : Fits s (x ^ (k : ℕ)) a) :
    Fits s (x ^ (k*2)) a.sq := by
  rw [pow_mul]; exact h.sq

theorem pow_odd {x k a b} (hx : Fits s x a) (h : Fits s (x ^ (k : ℕ)) b) :
    Fits s (x ^ (k*2+1)) (b.sq.mul a) := by
  rw [pow_succ]; exact h.pow_double.mul hx

theorem zpowNat {x k a} (h : Fits s (x ^ (k : ℕ)) a) :
    Fits s (x ^ (k : ℤ)) a := by
  simpa using h

theorem zpowNeg {x k a} (h : Fits s (x ^ (k : ℕ)) a) :
    Fits s (x ^ (-(k : ℤ))) a.inv := by
  rw [zpow_neg]; exact h.zpowNat.inv

end Fits

namespace Box

def floor (a : Box) : Box :=
  let l := ((a.sub .one).max .zero).l
  ⟨l, (a.max .zero).u⟩

def ceil (a : Box) : Box :=
  ⟨(a.max .zero).l, ((a.add .one).max .zero).u⟩

/-- Box for literals up to this scale. -/
def tiny : Box := ⟨.neg 0, .pos 1⟩

def lit (n : ℕ) : Box :=
  if n == 0 then .zero
  else if n == 1 then .one
  else if n ≤ 1000000000000000000000000000000 then tiny
  else ⟨.neg 0, .any⟩

end Box

namespace Fits

/-- a real cast for concise kernel expressions. -/
noncomputable def cast (n : ℕ) : ℝ := n

variable {s : Rate}

theorem floor {x a} (hx : Fits s x a) :
    Fits s (⌊x⌋₊ : ℝ) a.floor := by
  have hi : (⌊x⌋₊ : ℝ) ≤ Max.max x 0 :=
    (Nat.cast_le.mpr (Nat.floor_mono (le_max_left ..))).trans
      (Nat.floor_le (le_max_right ..))
  have lo : Max.max (x-1) 0 ≤ (⌊x⌋₊ : ℝ) :=
    max_le (sub_le_iff_le_add.mpr (Nat.lt_floor_add_one x).le) (Nat.cast_nonneg _)
  exact ⟨((hx.sub (one _)).max (zero _)).1.mono (neg_le_neg lo),
    (hx.max (zero _)).2.mono hi⟩

theorem ceil {x a} (hx : Fits s x a) :
    Fits s (⌈x⌉₊ : ℝ) a.ceil := by
  have hi : (⌈x⌉₊ : ℝ) ≤ Max.max (x+1) 0 := by
    rcases le_total 0 x with h | h
    · exact (Nat.ceil_lt_add_one h).le.trans (le_max_left ..)
    rw [Nat.ceil_eq_zero.mpr h, Nat.cast_zero]
    exact le_max_right ..
  have lo : Max.max x 0 ≤ (⌈x⌉₊ : ℝ) :=
    max_le (Nat.le_ceil x) (Nat.cast_nonneg _)
  exact ⟨(hx.max (zero _)).1.mono (neg_le_neg lo),
    ((hx.add (one _)).max (zero _)).2.mono hi⟩

theorem natNN (s : Rate) (k : ℕ) : Fits s k .nn :=
  nn _ _ (Nat.cast_nonneg _)

theorem lit (s : Rate) (n : ℕ) : Fits s n (Box.lit n) := by
  unfold Box.lit
  simp only [beq_iff_eq]
  split
  · next h => rw [h, Nat.cast_zero]; exact zero _
  next h0 =>
  split
  · next h => rw [h, Nat.cast_one]; exact one _
  have hlo : U.B s (-(n : ℝ)) (.neg 0) := by
    simpa only [U.B, L_zero, neg_le_neg_iff] using
      (show 1 ≤ (n : ℝ) by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0)
  split
  · next h =>
      have : (n : ℝ) ≤ 10^30 := by
        exact_mod_cast (show n ≤ 10^30 from h)
      exact ⟨hlo, this.trans (L_one_big s)⟩
  exact ⟨hlo, trivial⟩

variable {x y : ℕ} {a b : Box}

theorem natAdd (hx : Fits s x a) (hy : Fits s y b) :
    Fits s ↑(x+y) (a.add b) := by rw [Nat.cast_add]; exact hx.add hy

theorem natSucc (hx : Fits s x a) :
    Fits s ↑x.succ (a.add .one) := by rw [Nat.cast_succ]; exact hx.add (one _)

theorem natSub (hx : Fits s x a) (hy : Fits s y b) :
    Fits s ↑(x-y) ((a.sub b).max .zero) := by
  have h : ((x-y : ℕ) : ℝ) = Max.max ((x : ℝ) - y) 0 := by
    rcases le_total y x with h|h
    · rw [Nat.cast_sub h, max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr h))]
    rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero,
      max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr h))]
  rw [h]; exact (hx.sub hy).max (zero _)

theorem natMul (hx : Fits s x a) (hy : Fits s y b) :
    Fits s ↑(x*y) (a.mul b) := by rw [Nat.cast_mul]; exact hx.mul hy

theorem natMin (hx : Fits s x a) (hy : Fits s y b) :
    Fits s ↑(Min.min x y) (a.min b) := by rw [Nat.cast_min]; exact hx.min hy

theorem natMax (hx : Fits s x a) (hy : Fits s y b) :
    Fits s ↑(Max.max x y) (a.max b) := by rw [Nat.cast_max]; exact hx.max hy

theorem natDiv (hx : Fits s x a) (hy : Fits s y b) :
    Fits s ↑(x/y) (a.div b).floor := by
  rw [← Nat.floor_div_eq_div (K := ℝ)]
  exact (hx.div hy).floor

theorem natPow {x k : ℕ} {a} (h : Fits s ((x:ℝ)^k) a) :
    Fits s ↑(x^k) a := by rw [Nat.cast_pow]; exact h

end Fits

theorem _root_.OAI.NumberTheory.Beal.Rate.r_mono {s t : Rate} (hst : s ≤ t) {k : ℤ} (hk : 0 ≤ k) :
    s.r k ≤ t.r k := by
  rw [r_eq, r_eq]
  exact zpow_le_zpow_left₀ hk (Nat.cast_nonneg _) (Nat.cast_le.mpr hst)

theorem _root_.OAI.NumberTheory.Beal.Rate.r_anti {s t : Rate} (hst : s ≤ t) {k : ℤ} (hk : k ≤ 0) :
    t.r k ≤ s.r k := by
  simpa only [← Rate.r_neg, neg_neg] using
    inv_anti₀ (s.r_pos _) (Rate.r_mono hst (neg_nonneg.mpr hk))

namespace Box

def home (k : ℤ) := rung (k * res)
def homeOK (k : ℤ) : Bool := decide ((k * res).natAbs ≤ cap.toNat)

def foreign (k : ℤ) : Box :=
  if 0 < k then ⟨.neg 0, .any⟩ else if k < 0 then ⟨.zero, .pos 0⟩ else .one

end Box

namespace Fits

theorem home (s : Rate) (k : ℤ) (h : Box.homeOK k) :
    Fits s (s.r k) (.home k) := by
  simp only [Box.homeOK, decide_eq_true_eq] at h
  rw [L_rate s k h]
  exact rung ..

theorem foreign (s t : Rate) (k : ℤ) :
    Fits s (t.r k) (.foreign k) := by
  unfold Box.foreign
  split
  · next h =>
      refine ⟨?_, trivial⟩
      simpa only [U.B, neg_le_neg_iff, L_zero, t.r_zero] using
        t.r_strictMono.monotone h.le
  split
  · next h =>
      refine ⟨neg_nonpos.mpr (t.r_pos k).le, ?_⟩
      simpa only [U.B, L_zero, t.r_zero] using t.r_strictMono.monotone h.le
  rw [show k=0 by omega, Rate.r_zero]
  exact one _

end Fits

def Box.smaller (k : ℤ) : Box :=
  (foreign k).inter (if k < 0 then (home k).above else (home k).below)

def Box.larger (k : ℤ) : Box :=
  (foreign k).inter (if k < 0 then (home k).below else (home k).above)

namespace Fits

theorem smaller (s t : Rate) (k : ℤ) (h : Box.homeOK k) (ht : t ≤ s) :
    Fits s (t.r k) (.smaller k) := by
  refine (foreign ..).inter ?_
  split
  · exact (home s k h).above (Rate.r_anti ht (by omega))
  · exact (home s k h).below (Rate.r_mono ht (by omega))

theorem larger (s t : Rate) (k : ℤ) (h : Box.homeOK k) (ht : s ≤ t) :
    Fits s (t.r k) (.larger k) := by
  refine (foreign ..).inter ?_
  split
  · exact (home s k h).below (Rate.r_anti ht (by omega))
  · exact (home s k h).above (Rate.r_mono ht (by omega))

end Fits

namespace Fits

theorem viaN {s t : Rate} {k : ℕ} {a} (h : Fits s (t.r k) a) :
    Fits s (t.n k) a := by
  rw [Rate.cast_n]
  exact h

theorem viaBase {s t : Rate} {a} (h : Fits s (t.r 1) a) :
    Fits s t.base a := by
  rw [← t.r_one]
  exact h

end Fits

namespace Helper

theorem nToLe (x y : ℕ) (h : x ≤ y) : (x:ℝ) ≤ y := Nat.cast_le.mpr h
theorem nToEq (x y : ℕ) (h : x = y) : (x:ℝ) = y := congrArg _ h
theorem nOfLe (x y : ℕ) (h : (x:ℝ) ≤ y) : x ≤ y := Nat.cast_le.mp h
theorem nOfLt (x y : ℕ) (h : (x:ℝ) < y) : x < y := Nat.cast_lt.mp h
theorem nOfEq (x y : ℕ) (h : (x:ℝ) = y) : x = y := Nat.cast_inj.mp h
theorem toLe (x y : ℝ) (h : x < y) : x ≤ y := h.le
theorem eqToLe (x y : ℝ) (h : x = y) : x ≤ y := h.le
theorem eqToGe (x y : ℝ) (h : x = y) : y ≤ x := h.ge
theorem eqOfLe (x y : ℝ) : x ≤ y → y ≤ x → x = y := le_antisymm

end Helper
end OAI.NumberTheory.Beal.Rate.Ladder
