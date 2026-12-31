module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

/-!
# Interval arithmetic: core

Intervals for bounding quantities in ℝ. Endpoints are dyadic on a fixed grid,
using redundant signed representation. The error flag permits unconditional
enclosure lemmas even for operations such as inversion. Computations are
designed primarily for evaluation in Lean's kernel (using Nat primitives,
mostly straight-line). All bounds include rounding errors.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Checks

/-- A point on the dyadic grid. -/
structure Grid where
  plus : ℕ
  minus : ℕ
deriving Repr

namespace Grid

def bits : ℕ := 128

def unit : ℕ := 2 ^ bits

theorem unit_pos : 0 < unit := Nat.two_pow_pos _
theorem denom_pos : 0 < (unit : ℝ) := Nat.cast_pos.mpr unit_pos

noncomputable def raw (a : Grid) : ℝ := (a.plus : ℝ) - a.minus

noncomputable def val (a : Grid) : ℝ := a.raw / unit

theorem val_mul (a : Grid) : a.val * unit = a.raw := div_mul_cancel₀ _ denom_pos.ne'

theorem raw_le_raw {a b : Grid} : a.raw ≤ b.raw ↔ a.val ≤ b.val :=
  (div_le_div_iff_of_pos_right denom_pos).symm

instance : NatCast Grid := ⟨fun n => ⟨unit * n, 0⟩⟩
instance : Zero Grid := ⟨(0 : ℕ)⟩
instance : One Grid := ⟨(1 : ℕ)⟩

instance : Neg Grid := ⟨fun a => ⟨a.minus, a.plus⟩⟩
instance : Add Grid := ⟨fun a b => ⟨a.plus + b.plus, a.minus + b.minus⟩⟩
instance : Sub Grid := ⟨fun a b => a + -b⟩

/-- Positive and negative parts of the numerator. -/
def up (a : Grid) := a.plus - a.minus
def dn (a : Grid) := a.minus - a.plus

theorem raw_mk (p n : ℕ) : (mk p n).raw = (p : ℝ) - n := rfl

theorem val_mk (p n : ℕ) : (mk p n).val = ((p : ℝ) - n) / unit := rfl

theorem raw_neg (a : Grid) : (-a).raw = -a.raw := (neg_sub ..).symm

theorem raw_add (a b : Grid) : (a + b).raw = a.raw + b.raw := by
  change (mk (a.plus + b.plus) (a.minus + b.minus)).raw = _
  rw [raw_mk, Nat.cast_add, Nat.cast_add, raw, raw]
  ring

theorem raw_sub (a b : Grid) : (a - b).raw = a.raw - b.raw := by
  change (a + -b).raw = _
  rw [raw_add, raw_neg, sub_eq_add_neg]

@[simp] theorem val_neg (a : Grid) : (-a).val = -a.val := by
  rw [val, raw_neg, neg_div]; rfl

@[simp] theorem val_add (a b : Grid) : (a + b).val = a.val + b.val := by
  rw [val, raw_add, add_div]; rfl

@[simp] theorem val_sub (a b : Grid) : (a - b).val = a.val - b.val := by
  rw [val, raw_sub, sub_div]; rfl

@[simp] theorem val_natCast (n : ℕ) : (n : Grid).val = (n : ℝ) := by
  change (mk (unit * n) 0).val = _
  rw [val_mk, Nat.cast_mul, Nat.cast_zero, sub_zero, mul_div_cancel_left₀ _ denom_pos.ne']

@[simp] theorem val_zero : (0 : Grid).val = 0 := (val_natCast 0).trans Nat.cast_zero
@[simp] theorem val_one : (1 : Grid).val = 1 := (val_natCast 1).trans Nat.cast_one

@[simp] theorem val_ofNat (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : Grid).val = (ofNat(n) : ℝ) := val_natCast n

theorem up_eq (a : Grid) : (a.up : ℝ) = max a.raw 0 := by
  rcases le_total a.minus a.plus with h | h
  · rw [up, raw, max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr h)), Nat.cast_sub h]
  · rw [up, raw, max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr h)),
      Nat.sub_eq_zero_of_le h, Nat.cast_zero]

theorem dn_eq (a : Grid) : (a.dn : ℝ) = max (-a.raw) 0 := by
  rw [← raw_neg]
  exact up_eq (-a)

/-! ## Order operations -/

def le (a b : Grid) := Nat.ble (a.plus + b.minus) (b.plus + a.minus)
def lt (a b : Grid) := Nat.ble (a.plus + b.minus + 1) (b.plus + a.minus)

theorem le_iff (a b : Grid) : a.le b = true ↔ a.val ≤ b.val := by
  rw [le, Nat.ble_eq, ← raw_le_raw, raw, raw, le_sub_iff_add_le, ← add_sub_right_comm,
    sub_le_iff_le_add, ← Nat.cast_add, ← Nat.cast_add, Nat.cast_le]

theorem lt_iff (a b : Grid) : a.lt b = true ↔ a.val < b.val := by
  rw [← not_le, ← le_iff, le, lt, Nat.ble_eq, Nat.ble_eq, not_le]
  rfl

instance : Max Grid := ⟨fun a b => ⟨a.plus + (b - a).up, a.minus⟩⟩
instance : Min Grid := ⟨fun a b => -(max (-a) (-b))⟩

@[simp] theorem val_max (a b : Grid) : (max a b).val = max a.val b.val := by
  have r : (max a b).raw = max a.raw b.raw := by
    change (mk (a.plus + (b - a).up) a.minus).raw = _
    rw [raw_mk, Nat.cast_add, add_sub_right_comm, up_eq, raw_sub, ← Grid.raw, add_max,
      add_sub_cancel, add_zero, max_comm]
  rw [val, r]
  exact (max_div_div_right denom_pos.le _ _).symm

@[simp] theorem val_min (a b : Grid) : (min a b).val = min a.val b.val := by
  change (-max (-a) (-b)).val = _
  rw [val_neg, val_max, val_neg, val_neg]
  rcases le_total a.val b.val with h | h
  · rw [min_eq_left h, max_eq_left (neg_le_neg h), neg_neg]
  · rw [min_eq_right h, max_eq_right (neg_le_neg h), neg_neg]

end Grid

/-- Closed interval (possibly empty); denotes all of ℝ if `err` is nonzero. -/
structure Iv where
  lo : Grid
  hi : Grid
  err : ℕ := 0
deriving Repr

namespace Iv

def Mem (i : Iv) (x : ℝ) : Prop :=
  i.err = 0 → i.lo.val ≤ x ∧ x ≤ i.hi.val

def point (a : Grid) : Iv := ⟨a, a, 0⟩

def interval (a b : Grid) : Iv := ⟨a, b, 0⟩

instance : NatCast Iv := ⟨fun n => point n⟩
instance : Zero Iv := ⟨(0 : ℕ)⟩
instance : One Iv := ⟨(1 : ℕ)⟩

theorem mem_interval {a b : Grid} {x : ℝ} (ha : a.val ≤ x) (hb : x ≤ b.val) :
    (interval a b).Mem x :=
  fun _ => ⟨ha, hb⟩

theorem mem_point (a : Grid) : (point a).Mem a.val :=
  mem_interval le_rfl le_rfl

theorem mem_natCast (n : ℕ) : (n : Iv).Mem (n : ℝ) :=
  Grid.val_natCast n ▸ mem_point (n : Grid)

theorem mem_zero : (0 : Iv).Mem 0 := Grid.val_zero ▸ mem_point 0
theorem mem_one : (1 : Iv).Mem 1 := Grid.val_one ▸ mem_point 1

theorem mem_ofNat (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : Iv).Mem (ofNat(n) : ℝ) :=
  mem_natCast n

variable {i j : Iv} {x y : ℝ}

/-! ## Arithmetic -/

instance : Add Iv := ⟨fun i j => ⟨i.lo + j.lo, i.hi + j.hi, i.err + j.err⟩⟩
instance : Neg Iv := ⟨fun i => ⟨-i.hi, -i.lo, i.err⟩⟩
instance : Sub Iv := ⟨fun i j => i + -j⟩

theorem Mem.add (h : i.Mem x) (k : j.Mem y) : (i + j).Mem (x + y) := by
  intro e
  have a := h (Nat.eq_zero_of_add_eq_zero_right e)
  have b := k (Nat.eq_zero_of_add_eq_zero_left e)
  exact ⟨(Grid.val_add ..).trans_le (add_le_add a.1 b.1),
    (add_le_add a.2 b.2).trans_eq (Grid.val_add ..).symm⟩

theorem Mem.neg (h : i.Mem x) : (-i).Mem (-x) :=
  fun e => ⟨(Grid.val_neg _).trans_le (neg_le_neg (h e).2),
    (neg_le_neg (h e).1).trans_eq (Grid.val_neg _).symm⟩

theorem Mem.sub (h : i.Mem x) (k : j.Mem y) : (i - j).Mem (x - y) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

instance : Max Iv := ⟨fun i j => ⟨max i.lo j.lo, max i.hi j.hi, i.err + j.err⟩⟩
instance : Min Iv := ⟨fun i j => ⟨min i.lo j.lo, min i.hi j.hi, i.err + j.err⟩⟩

theorem Mem.max (h : i.Mem x) (k : j.Mem y) : (max i j).Mem (max x y) := by
  intro e
  have a := h (Nat.eq_zero_of_add_eq_zero_right e)
  have b := k (Nat.eq_zero_of_add_eq_zero_left e)
  exact ⟨(Grid.val_max ..).trans_le (max_le_max a.1 b.1),
    (max_le_max a.2 b.2).trans_eq (Grid.val_max ..).symm⟩

theorem Mem.min (h : i.Mem x) (k : j.Mem y) : (min i j).Mem (min x y) := by
  intro e
  have a := h (Nat.eq_zero_of_add_eq_zero_right e)
  have b := k (Nat.eq_zero_of_add_eq_zero_left e)
  exact ⟨(Grid.val_min ..).trans_le (min_le_min a.1 b.1),
    (min_le_min a.2 b.2).trans_eq (Grid.val_min ..).symm⟩

/-! ## Comparison and set operations -/

def le (i j : Iv) : Bool := (i.err + j.err == 0) && i.hi.le j.lo

def lt (i j : Iv) : Bool := (i.err + j.err == 0) && i.hi.lt j.lo

theorem le_iff : i.le j = true ↔ (i.err = 0 ∧ j.err = 0) ∧ i.hi.val ≤ j.lo.val := by
  rw [le, Bool.and_eq_true, beq_iff_eq, Nat.add_eq_zero_iff, Grid.le_iff]

theorem lt_iff : i.lt j = true ↔ (i.err = 0 ∧ j.err = 0) ∧ i.hi.val < j.lo.val := by
  rw [lt, Bool.and_eq_true, beq_iff_eq, Nat.add_eq_zero_iff, Grid.lt_iff]

theorem Mem.le (h : i.Mem x) (k : j.Mem y) (c : i.le j = true) : x ≤ y := by
  obtain ⟨⟨a, b⟩, g⟩ := le_iff.mp c
  exact (h a).2.trans (g.trans (k b).1)

theorem Mem.lt (h : i.Mem x) (k : j.Mem y) (c : i.lt j = true) : x < y := by
  obtain ⟨⟨a, b⟩, g⟩ := lt_iff.mp c
  exact (h a).2.trans_lt (g.trans_le (k b).1)

def hull (i j : Iv) : Iv := ⟨min i.lo j.lo, max i.hi j.hi, i.err + j.err⟩

theorem Mem.hull_left (h : i.Mem x) (j : Iv) : (i.hull j).Mem x := by
  intro e
  have a := h (Nat.eq_zero_of_add_eq_zero_right e)
  exact ⟨(Grid.val_min ..).trans_le ((min_le_left ..).trans a.1),
    (a.2.trans (le_max_left ..)).trans_eq (Grid.val_max ..).symm⟩

theorem Mem.hull_right (h : j.Mem x) (i : Iv) : (i.hull j).Mem x := by
  intro e
  have a := h (Nat.eq_zero_of_add_eq_zero_left e)
  exact ⟨(Grid.val_min ..).trans_le ((min_le_right ..).trans a.1),
    (a.2.trans (le_max_right ..)).trans_eq (Grid.val_max ..).symm⟩

theorem mem_of_between {z : ℝ} (a : i.Mem x) (b : i.Mem y) (p : x ≤ z) (q : z ≤ y) :
    i.Mem z :=
  fun e => ⟨(a e).1.trans p, q.trans (b e).2⟩

/-- Intersect (propagates errors). -/
def inter (i j : Iv) : Iv := ⟨max i.lo j.lo, min i.hi j.hi, i.err + j.err⟩

theorem Mem.inter (h : i.Mem x) (k : j.Mem x) : (i.inter j).Mem x := by
  intro e
  have a := h (Nat.eq_zero_of_add_eq_zero_right e)
  have b := k (Nat.eq_zero_of_add_eq_zero_left e)
  exact ⟨(Grid.val_max ..).trans_le (max_le a.1 b.1),
    (le_min a.2 b.2).trans_eq (Grid.val_min ..).symm⟩

/-- Interval inclusion test. As with comparisons, require no errors. -/
def subset (i j : Iv) : Bool :=
  (i.err + j.err == 0) && j.lo.le i.lo && i.hi.le j.hi

theorem Mem.subset (h : i.Mem x) (c : i.subset j = true) : j.Mem x := by
  simp only [Iv.subset, Bool.and_eq_true, beq_iff_eq, Nat.add_eq_zero_iff, Grid.le_iff] at c
  have a := h c.1.1.1
  exact fun _ => ⟨c.1.2.trans a.1, a.2.trans c.2⟩

end Iv

/-! ## Grid scaling and rounding -/

namespace Grid

/-- Natural-number maximum expressed without branching. -/
def high (x y : ℕ) := x + (y - x)

theorem high_eq (x y : ℕ) : high x y = max x y := by unfold high; omega

def scale (x : Grid) (n : ℕ) : Grid := ⟨n * x.plus, n * x.minus⟩

theorem val_scale (x : Grid) (n : ℕ) : (x.scale n).val = n * x.val := by
  rw [scale, val_mk, Nat.cast_mul, Nat.cast_mul, ← mul_sub, mul_div_assoc]
  rfl

/-- Upper quotient (for positive denominator). -/
def ceilQuot (x d : ℕ) := ((d - 1) + x) / d

theorem le_ceilQuot_mul (x : ℕ) {d : ℕ} (h : 0 < d) : x ≤ ceilQuot x d * d := by
  have a := Nat.lt_mul_div_succ ((d - 1) + x) h
  rw [mul_add, mul_one] at a
  rw [ceilQuot, mul_comm]
  omega

/-- Lower rounding. Divide the components of the representation,
rounding each separately so also fast for one-sided inputs. -/
def round (x : Grid) (d : ℕ) : Grid :=
  ⟨x.plus / d, ceilQuot x.minus d⟩

theorem raw_round_le (x : Grid) {d : ℕ} (h : 0 < d) :
    (x.round d).raw * d ≤ x.raw := by
  rw [round, raw_mk, sub_mul, ← Nat.cast_mul, ← Nat.cast_mul]
  exact sub_le_sub (Nat.cast_le.mpr (Nat.div_mul_le_self ..))
    (Nat.cast_le.mpr (le_ceilQuot_mul _ h))

theorem val_round_le (x : Grid) (d : ℕ) : (x.round d).val ≤ x.val / d := by
  rcases d.eq_zero_or_pos with e | h
  · simp [e, round, ceilQuot, val_mk]
  rw [le_div_iff₀ (Nat.cast_pos.mpr h), val, val, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (raw_round_le x h) denom_pos.le

end Grid

/-! ## Multiplication

We split endpoint values into positive and negative parts. For any a,b,
`ab = a⁺b⁺ + a⁻b⁻ - max (a⁺b⁻) (a⁻b⁺)`, since one cross term vanishes.
Bounding each part separately gives exact interval multiplication before
rounding, with no sign decisions needed.
-/

namespace Iv

open Grid

variable {i j : Iv} {x y : ℝ}

private theorem split_mul (a b : ℝ) :
    a * b = max a 0 * max b 0 + max (-a) 0 * max (-b) 0 -
      max (max a 0 * max (-b) 0) (max (-a) 0 * max b 0) := by
  have e : b = max b 0 - max (-b) 0 := by
    rcases le_total 0 b with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  conv_lhs => rw [e]
  rcases le_total 0 a with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), zero_mul, add_zero, zero_mul,
      max_eq_left (mul_nonneg h (le_max_right _ _)), mul_sub]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_mul, zero_add, zero_mul,
      max_eq_right (mul_nonneg (neg_nonneg.mpr h) (le_max_right _ _))]
    ring

private theorem parts_mul {a b c d : ℝ} (h : a ≤ b) (k : c ≤ d) :
    max a 0 * max c 0 ≤ max b 0 * max d 0 :=
  mul_le_mul (max_le_max h le_rfl) (max_le_max k le_rfl) (le_max_right ..) (le_max_right ..)

/-- Lower product before rescaling (numerator of the result). -/
def lower (i j : Iv) : Grid :=
  ⟨i.lo.up * j.lo.up + i.hi.dn * j.hi.dn,
   high (i.hi.up * j.lo.dn) (i.lo.dn * j.hi.up)⟩

private theorem lower_bound {a b : ℝ}
    (la : i.lo.raw ≤ a) (ua : a ≤ i.hi.raw)
    (lb : j.lo.raw ≤ b) (ub : b ≤ j.hi.raw) :
    (i.lower j).raw ≤ a * b := by
  rw [lower, raw_mk, Nat.cast_add, high_eq, Nat.cast_max, split_mul a b]
  simp only [Nat.cast_mul, up_eq, dn_eq]
  exact sub_le_sub (add_le_add (parts_mul la lb) (parts_mul (neg_le_neg ua) (neg_le_neg ub)))
    (max_le_max (parts_mul ua (neg_le_neg lb)) (parts_mul (neg_le_neg la) ub))

theorem Mem.raw_bounds (h : i.Mem x) (e : i.err = 0) :
    i.lo.raw ≤ x * unit ∧ x * unit ≤ i.hi.raw :=
  ⟨(div_le_iff₀ denom_pos).mp (h e).1, (le_div_iff₀ denom_pos).mp (h e).2⟩

instance : Mul Iv := ⟨fun i j =>
  ⟨(i.lower j).round unit, -(((-i).lower j).round unit), i.err + j.err⟩⟩

private theorem round_mul_le {z : Grid}
    (h : z.raw ≤ x * unit * (y * unit)) :
    (z.round unit).val ≤ x * y := by
  apply (div_le_iff₀ denom_pos).mpr
  rw [← mul_le_mul_iff_of_pos_right denom_pos, mul_assoc (x * y), mul_mul_mul_comm x]
  exact (z.raw_round_le unit_pos).trans h

private theorem mul_bound (h : i.Mem x) (k : j.Mem y) (e : i.err + j.err = 0) :
    ((i.lower j).round unit).val ≤ x * y := by
  have a := h.raw_bounds (Nat.eq_zero_of_add_eq_zero_right e)
  have b := k.raw_bounds (Nat.eq_zero_of_add_eq_zero_left e)
  exact round_mul_le (lower_bound a.1 a.2 b.1 b.2)

theorem Mem.mul (h : i.Mem x) (k : j.Mem y) : (i * j).Mem (x * y) := by
  intro e
  refine ⟨mul_bound h k e, ?_⟩
  change _ ≤ (-(((-i).lower j).round unit)).val
  rw [val_neg, ← neg_le_neg_iff, neg_neg, ← neg_mul]
  exact mul_bound h.neg k e

/-! ## Squaring -/

def near (i : Iv) := high i.lo.up i.hi.dn

def far (i : Iv) := high i.hi.up i.lo.dn

def abs (i : Iv) : Iv := ⟨⟨i.near, 0⟩, ⟨i.far, 0⟩, i.err⟩

def sq (i : Iv) : Iv :=
  ⟨(Grid.mk (i.near ^ 2) 0).round unit,
   -((Grid.mk 0 (i.far ^ 2)).round unit),
   i.err⟩

theorem Mem.abs_bounds (h : i.Mem x) (e : i.err = 0) :
    (i.near : ℝ) ≤ |x * unit| ∧ |x * unit| ≤ i.far := by
  obtain ⟨a, b⟩ := h.raw_bounds e
  simp only [near, far, high_eq, Nat.cast_max, up_eq, dn_eq]
  constructor
  · exact max_le (max_le (a.trans (le_abs_self _)) (abs_nonneg _))
      (max_le ((neg_le_neg b).trans (neg_le_abs _)) (abs_nonneg _))
  · exact max_le_max (b.trans (le_max_left _ _)) ((neg_le_neg a).trans (le_max_left _ _))

theorem Mem.abs (h : i.Mem x) : i.abs.Mem |x| := by
  intro e
  change (Grid.mk i.near 0).val ≤ _ ∧ _ ≤ (Grid.mk i.far 0).val
  rw [val_mk, val_mk, Nat.cast_zero, sub_zero, sub_zero,
    div_le_iff₀ denom_pos, le_div_iff₀ denom_pos]
  have b := h.abs_bounds e
  rwa [abs_mul, abs_of_pos denom_pos] at b

theorem Mem.sq (h : i.Mem x) : i.sq.Mem (x ^ 2) := by
  rw [pow_two]
  intro e
  have b := h.abs_bounds e
  constructor
  · refine round_mul_le (z := Grid.mk _ 0) ?_
    rw [raw_mk, Nat.cast_zero, sub_zero, Nat.cast_pow, ← pow_two, ← sq_abs (x * unit)]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) b.1 _
  · change _ ≤ (-((Grid.mk 0 (i.far ^ 2)).round unit)).val
    rw [val_neg, ← neg_le_neg_iff, neg_neg, ← neg_mul]
    apply round_mul_le
    rw [raw_mk, Nat.cast_zero, zero_sub, Nat.cast_pow, neg_mul, neg_mul, neg_le_neg_iff,
      ← pow_two, ← sq_abs (x * unit)]
    exact pow_le_pow_left₀ (abs_nonneg _) b.2 _

/-- Powers for small natural exponents. For intervals straddling
zero, odd powers beyond the first may give wider enclosures. -/
def pow (i : Iv) : ℕ → Iv
  | 0 => 1
  | 1 => i
  | 2 => i.sq
  | n + 3 => pow i (n + 1) * i.sq

instance : Pow Iv ℕ := ⟨pow⟩

theorem Mem.pow (h : i.Mem x) (n : ℕ) : (i ^ n).Mem (x ^ n) := by
  change (i.pow n).Mem _
  induction n using Iv.pow.induct with
  | case1 =>
    rw [Iv.pow, pow_zero]
    exact mem_one
  | case2 =>
    rw [Iv.pow, pow_one]
    exact h
  | case3 =>
    rw [Iv.pow]
    exact h.sq
  | case4 n ih =>
    rw [Iv.pow, show n.succ.succ.succ = (n + 1) + 2 from rfl, pow_add]
    exact ih.mul h.sq

/-! ## Cheaper scaling operations -/

def scale (i : Iv) (n : ℕ) : Iv :=
  ⟨i.lo.scale n, i.hi.scale n, i.err⟩

theorem Mem.scale (h : i.Mem x) (n : ℕ) : (i.scale n).Mem ((n : ℝ) * x) := by
  intro e
  change (i.lo.scale n).val ≤ _ ∧ _ ≤ (i.hi.scale n).val
  rw [val_scale, val_scale]
  exact ⟨mul_le_mul_of_nonneg_left (h e).1 (Nat.cast_nonneg _),
    mul_le_mul_of_nonneg_left (h e).2 (Nat.cast_nonneg _)⟩

def divNat (i : Iv) (n : ℕ) : Iv :=
  ⟨i.lo.round n, -((-i.hi).round n), i.err⟩

theorem Mem.divNat (h : i.Mem x) (n : ℕ) : (i.divNat n).Mem (x / n) := by
  intro e
  have p := Nat.cast_nonneg (α := ℝ) n
  constructor
  · exact (val_round_le _ n).trans (div_le_div_of_nonneg_right (h e).1 p)
  · change _ ≤ (-((-i.hi).round n)).val
    rw [val_neg, ← neg_le_neg_iff, neg_neg, ← neg_div]
    refine (val_round_le _ n).trans (div_le_div_of_nonneg_right ?_ p)
    rw [val_neg]
    exact neg_le_neg (h e).2

end Iv

/-! ## Inversion -/

namespace Grid

def lowerInv (a : Grid) : Grid :=
  ⟨unit ^ 2 / a.up, ceilQuot (unit ^ 2) a.dn⟩

private theorem quot_le (n d : ℕ) :
    ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / d ∧ (n : ℝ) / d ≤ ceilQuot n d := by
  rcases d.eq_zero_or_pos with e | h
  · simp [e, ceilQuot]
  rw [le_div_iff₀ (Nat.cast_pos.mpr h), div_le_iff₀ (Nat.cast_pos.mpr h),
    ← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_le, Nat.cast_le]
  exact ⟨Nat.div_mul_le_self .., le_ceilQuot_mul _ h⟩

theorem val_lowerInv_le (a : Grid) : a.lowerInv.val ≤ a.val⁻¹ := by
  rw [lowerInv, val_mk, div_le_iff₀ denom_pos]
  refine (sub_le_sub (quot_le ..).1 (quot_le ..).2).trans_eq ?_
  rw [up_eq, dn_eq, Nat.cast_pow, val, inv_div]
  rcases le_total 0 a.raw with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), div_zero]
    ring
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), div_zero]
    ring

end Grid

namespace Iv

open Grid

instance : Inv Iv := ⟨fun i =>
  ⟨i.hi.lowerInv, -((-i.lo).lowerInv), i.err + (1 - (i.lo.up + i.hi.dn))⟩⟩

private theorem anti_neg {a b : ℝ} (h : a ≤ b) (hb : b < 0) :
    b⁻¹ ≤ a⁻¹ := by
  rw [← neg_le_neg_iff, ← inv_neg, ← inv_neg]
  exact inv_anti₀ (neg_pos.mpr hb) (neg_le_neg h)

private theorem inverse_bounds {i : Iv} {x : ℝ} (h : i.Mem x)
    (e : (i⁻¹).err = 0) :
    i.hi.val⁻¹ ≤ x⁻¹ ∧ x⁻¹ ≤ i.lo.val⁻¹ := by
  change i.err + (1 - (i.lo.up + i.hi.dn)) = 0 at e
  obtain ⟨a, b⟩ := h (Nat.eq_zero_of_add_eq_zero_right e)
  have sign : 0 < i.lo.up ∨ 0 < i.hi.dn := by omega
  rcases sign with r | r
  · have p := Nat.cast_pos (α := ℝ) |>.mpr r
    rw [up_eq, lt_max_iff, or_iff_left (lt_irrefl _)] at p
    have q : 0 < i.lo.val := div_pos p denom_pos
    exact ⟨inv_anti₀ (q.trans_le a) b, inv_anti₀ q a⟩
  · have p := Nat.cast_pos (α := ℝ) |>.mpr r
    rw [dn_eq, lt_max_iff, or_iff_left (lt_irrefl _), neg_pos] at p
    have q : i.hi.val < 0 := div_neg_of_neg_of_pos p denom_pos
    exact ⟨anti_neg b q, anti_neg a (b.trans_lt q)⟩

theorem Mem.inv {i : Iv} {x : ℝ} (h : i.Mem x) : i⁻¹.Mem x⁻¹ := by
  intro e
  obtain ⟨a, b⟩ := inverse_bounds h e
  refine ⟨(val_lowerInv_le _).trans a, b.trans ?_⟩
  change _ ≤ (-((-i.lo).lowerInv)).val
  rw [val_neg, ← neg_le_neg_iff, neg_neg, ← inv_neg, ← val_neg]
  exact val_lowerInv_le _

instance : Div Iv := ⟨fun i j => i * j⁻¹⟩

theorem Mem.div {i j : Iv} {x y : ℝ} (h : i.Mem x) (k : j.Mem y) :
    (i / j).Mem (x / y) := by
  rw [div_eq_mul_inv]
  exact h.mul k.inv

end Iv

/-! ## Roots

Use a fixed number of Newton steps on the integer radicand. Soundness does
not depend on the estimate: take a positive integer near the root and also
the corresponding quotient to get a lower and an upper bound. Designed to
be accurate to a few units on the grid for the sizes here (integer radicand
up to about 500 bits).
-/

namespace Grid

/-- Heuristic scale: floor of bit-length divided by 8 (up to 512 bits).
Spread the top bit downwards; then count the whole bytes by summing mod 255. -/
def byteScale (n : ℕ) : ℕ :=
  let fill k x := x ||| (x >>> k)
  let x := fill 16 (fill 8 (fill 4 (fill 2 (fill 1 n))))
  let y := fill 256 (fill 128 (fill 64 (fill 32 x)))
  ((y >>> 7) &&& ((2 ^ 512 - 1) / 255)) % 255

def sqrtGuess (n : ℕ) : ℕ :=
  let seed := 3 <<< (4 * byteScale n)
  (fun x => (x + n / x) / 2)^[9] seed + 1

def cbrtGuess (n : ℕ) : ℕ :=
  let seed := 1 <<< ((8 * byteScale n + 5) / 3)
  (fun x => (2 * x + n / (x ^ 2)) / 3)^[10] seed + 1

def low (x y : ℕ) := x - (x - y)

theorem low_eq (x y : ℕ) : low x y = min x y := by unfold low; omega

def rootLo (n k a : ℕ) := low a (n / a ^ k)

def rootHi (n k a : ℕ) := low n (high a (n / a ^ k + 1))

private theorem lo_pow (n k a : ℕ) : rootLo n k a ^ (k + 1) ≤ n := by
  rw [rootLo, low_eq, pow_succ']
  refine le_trans ?_ (Nat.div_mul_le_self n (a ^ k))
  exact Nat.mul_le_mul (min_le_right ..) (Nat.pow_le_pow_left (min_le_left ..) _)

private theorem hi_pow (n k : ℕ) {a : ℕ} (ha : 0 < a) :
    n ≤ rootHi n k a ^ (k + 1) := by
  rw [rootHi, low_eq, high_eq]
  rcases min_choice n (max a (n / a ^ k + 1)) with h | h
  · rw [h]
    exact Nat.le_self_pow (Nat.succ_ne_zero _) _
  rw [h, pow_succ]
  refine (Nat.lt_mul_div_succ n (pow_pos ha k)).le.trans ?_
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left ..) _) (le_max_right ..)

def sqrtLo (x : Grid) : Grid :=
  let n := unit * x.up
  ⟨rootLo n 1 (sqrtGuess n), 0⟩

def sqrtHi (x : Grid) : Grid :=
  let n := unit * x.up
  ⟨rootHi n 1 (sqrtGuess n), 0⟩

private theorem sqrt_raw (x : Grid) :
    (Real.sqrt x.val * unit) ^ 2 = ((unit * x.up : ℕ) : ℝ) := by
  rw [mul_pow, Real.sq_sqrt', Nat.cast_mul, up_eq, sq, ← mul_assoc, max_mul_of_nonneg _ _
    denom_pos.le, zero_mul, val_mul, mul_comm]

theorem sqrt_lo (x : Grid) : x.sqrtLo.val ≤ Real.sqrt x.val := by
  rw [sqrtLo, val_mk, Nat.cast_zero, sub_zero, div_le_iff₀ denom_pos,
    ← sq_le_sq₀ (Nat.cast_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) denom_pos.le),
    sqrt_raw, ← Nat.cast_pow, Nat.cast_le]
  exact lo_pow _ 1 _

theorem sqrt_hi (x : Grid) : Real.sqrt x.val ≤ x.sqrtHi.val := by
  rw [sqrtHi, val_mk _ 0, Nat.cast_zero, sub_zero, le_div_iff₀ denom_pos,
    ← sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) denom_pos.le) (Nat.cast_nonneg _),
    sqrt_raw, ← Nat.cast_pow, Nat.cast_le]
  exact hi_pow _ 1 (Nat.zero_lt_succ _)

/-- Bounds on the signed cube root of an endpoint. -/
def cbrt (x : Grid) : Grid × Grid :=
  let m := x.up + x.dn
  let n := unit ^ 2 * m
  let a := cbrtGuess n
  let l := rootLo n 2 a
  let u := rootHi n 2 a
  let t := x.dn / x.dn
  let p := 1 - t
  (⟨p * l, t * u⟩, ⟨p * u, t * l⟩)

private theorem cbrt_raw (x : Grid) :
    x.cbrt.1.raw ^ 3 ≤ (unit : ℝ) ^ 2 * x.raw ∧ (unit : ℝ) ^ 2 * x.raw ≤ x.cbrt.2.raw ^ 3 := by
  let n := unit ^ 2 * (x.up + x.dn)
  let l := rootLo n 2 (cbrtGuess n)
  let u := rootHi n 2 (cbrtGuess n)
  let t := x.dn / x.dn
  have lo : (l : ℝ) ^ 3 ≤ (n : ℝ) := by rw [← Nat.cast_pow, Nat.cast_le]; exact lo_pow n 2 _
  have hi : (n : ℝ) ≤ (u : ℝ) ^ 3 := by
    rw [← Nat.cast_pow, Nat.cast_le]
    exact hi_pow n 2 (Nat.zero_lt_succ _)
  have eq : (n : ℝ) = (unit : ℝ) ^ 2 * (max x.raw 0 + max (-x.raw) 0) := by
    unfold n
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, up_eq, dn_eq]
  change (mk ((1 - t) * l) (t * u)).raw ^ 3 ≤ _ ∧
    _ ≤ (mk ((1 - t) * u) (t * l)).raw ^ 3
  rcases le_or_gt 0 x.raw with h | h
  · have dn0 : x.dn = 0 := by
      rw [← Nat.cast_eq_zero (R := ℝ), dn_eq, max_eq_right (neg_nonpos.mpr h)]
    have z : t = 0 := by simp only [t, dn0, Nat.zero_div]
    rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero] at eq
    simp only [z, tsub_zero, one_mul, zero_mul, raw_mk, Nat.cast_zero, ← eq]
    exact ⟨lo, hi⟩
  · have dnpos : 0 < x.dn := by
      rw [← Nat.cast_pos (α := ℝ), dn_eq, max_eq_left (neg_pos.mpr h).le]
      exact neg_pos.mpr h
    have one : t = 1 := Nat.div_self dnpos
    rw [max_eq_right h.le, max_eq_left (neg_pos.mpr h).le, zero_add, mul_neg] at eq
    have odd : Odd 3 := ⟨1, rfl⟩
    simp only [one, tsub_self, zero_mul, one_mul, raw_mk, Nat.cast_zero, zero_sub,
      odd.neg_pow]
    rw [← neg_eq_iff_eq_neg.mpr eq, neg_le_neg_iff, neg_le_neg_iff]
    exact ⟨hi, lo⟩

theorem cbrt_bounds (x : Grid) :
    x.cbrt.1.val ^ 3 ≤ x.val ∧ x.val ≤ x.cbrt.2.val ^ 3 := by
  have z : x.val = ((unit : ℝ) ^ 2 * x.raw) / (unit : ℝ) ^ 3 :=
    (mul_div_mul_left x.raw unit (pow_pos denom_pos 2).ne').symm
  rw [z]
  simp only [val, div_pow, div_le_div_iff_of_pos_right (pow_pos denom_pos 3)]
  exact x.cbrt_raw

end Grid

namespace Iv

def sqrt (i : Iv) : Iv := ⟨i.lo.sqrtLo, i.hi.sqrtHi, i.err⟩

def cbrt (i : Iv) : Iv := ⟨i.lo.cbrt.1, i.hi.cbrt.2, i.err⟩

theorem Mem.sqrt {i : Iv} {x : ℝ} (h : i.Mem x) : i.sqrt.Mem (Real.sqrt x) :=
  fun e => ⟨i.lo.sqrt_lo.trans (Real.sqrt_le_sqrt (h e).1),
    (Real.sqrt_le_sqrt (h e).2).trans i.hi.sqrt_hi⟩

theorem Mem.cbrt {i : Iv} {x y : ℝ} (h : i.Mem x) (p : y ^ 3 = x) : i.cbrt.Mem y := by
  subst x
  intro e
  have odd : Odd 3 := ⟨1, rfl⟩
  exact ⟨odd.strictMono_pow.le_iff_le.mp (i.lo.cbrt_bounds.1.trans (h e).1),
    odd.strictMono_pow.le_iff_le.mp ((h e).2.trans i.hi.cbrt_bounds.2)⟩

end Iv
end OAI.MathematicalPhysics.NewtonianGravity.Two.Checks
