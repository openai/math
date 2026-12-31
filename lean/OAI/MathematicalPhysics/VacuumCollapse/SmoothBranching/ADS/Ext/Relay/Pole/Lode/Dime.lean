module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PairLift
public meta import OAI.MathematicalPhysics.VacuumCollapse.Attributes

/-!
# Arithmetic with monomial error bounds

For much of the polar construction we make fairly explicit estimates,
but only keeping track of decimal orders of magnitude, along with powers
of a handful of parameters like the grain size and the spin. For many
of our applications estimates will need to include one derivative.

`Cost x f b` keeps track of such an estimate, with a bound `b`. Here we
develop an elementary calculus to prove these, including automation
(`dime`) in terms of a *basis* of scales. Think of grades consisting
of the exponents in the monomial bounds, expressed in a system where
inequalities are checked componentwise.

## Usage

`dime b [h₁, h₂, ...]`, with:

* Goal (or structure of these): `Cost x f r` (estimate function by
  cost rules, compare with lower bound on the budget); `size y ≤ r`,
  `|y| ≤ r` or `y ≤ r` (same strategy, using the cost of a constant function);
  or `0 < r`.
* `b : Dime.Board` specifies four scales, all ≥ 1. An additional scale
  is always 10. All bounds are monomials (`b.tick i`, with exponent vector
  `i : Dime.Grade`).
* Hints (or structures): `b.tick i = r` (price `r` exactly); cost bounds;
  size/absolute-value upper bounds; `r ≤ y` for lower bounds on `y`;
  `r ≤ |y|` for absolute-value lower bounds (useful when dividing by `y`).
  Resolves ambiguity in favor of upper bounds. In each case prices the RHS
  (LHS, for lower bounds) recursively.
  Thus the hints should be oriented unambiguously and well-founded!
  A cost bound is also indexed as a bound for the value on its own.
* Assumes `[Zoom] [GenericTheory] [ArcTheory]`, and `Pouch` instances
  (bundle of Cartesian data; available for concrete vectors, matrices,
  products).
* See also `DimeMore` (examples and rules for vectors, small matrices;
  also trig and square root, assuming `[ElemTheory]`).

Numerals are estimated to the nearest power of ten in the required direction.
Addition loses a digit, multiplication does not. Inverses require both an
upper and a lower estimate. Lower estimates for themselves support just
a smaller monomial grammar, and are always strictly positive. Even zero as
an upper bound gets a (very small) positive monomial majorant;
one needs all budgets to have positive slack.

Some limitations:

* This is an internal tally tactic for this directory. In particular
  use the attributes only as here (trusted exposed definitions and
  the specified rule grammar); do not mix different extensions of
  the rule set lightly. Structures in goals/hints should be ordinary
  public records of constraints (no indices, dependencies or recursion).
  Hints and the board must elaborate completely. The goal shouldn't
  have holes, including typeclass or universe metavariables.
* Hints have priority, then common-head difference rules, then
  difference recovery (if a hint estimates `f-g`, use it and ask
  for `g` to estimate `f`), then ordinary rules.
  This can miss better bounds (e.g. two expensive terms with direct cheap
  bounds might end up differenced at high cost). Conversely to estimate
  an error, make sure to write the model expressions in parallel, with
  common heads visible. In general difference rules for nonlinear functions
  expect both error bounds on the inputs and cost bounds on the model
  (second) inputs.
* Matching heuristics (e.g. for projections of vectors) are incomplete.
  Hint keys are largely syntactic (head beta reduction; look at explicit
  arguments). The final unification uses instances transparency. Some
  defeq problems can still be expensive, especially on false matches;
  for complex estimates it is helpful to split and provide explicit
  intermediate hints.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Lode

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped KArith
open Ultra ZoomCalc
open ZoomCalc.Cart (size)
open scoped Matrix
variable [Zoom]

/-- A bundled Cartesian typeclass, for smaller terms and fast synthesis.
Here we need only a few ways to build such types. -/
class Pouch (X : Type) where
  [group : AddCommGroup X]
  [moduleK : Module K X]
  [price : Prices X]
  [arc : Arcs X]
  [cart : Cart X]

attribute [reducible] Pouch.group Pouch.moduleK Pouch.price Pouch.arc Pouch.cart
attribute [local instance low] Pouch.group Pouch.moduleK Pouch.price Pouch.arc Pouch.cart

namespace Pouch
variable {X Y : Type} [Pouch X] [Pouch Y]

@[reducible] instance : Pouch K := {}
@[reducible] instance : Pouch (X × Y) := {}
@[reducible] instance {ι : Type} [Finite ι] : Pouch (ι → X) := {}
@[reducible] instance {ι ν : Type} [Finite ι] [Finite ν] : Pouch (Matrix ι ν X) := {}
end Pouch

/-- Cost at one point, including first derivative. -/
structure Cost {X Y : Type} [Pouch X] [Pouch Y]
    (x : X) (f : X → Y) (b : K) : Prop where
  hol : HolAt f x
  sum (v : X) : size v ≤ 1 → size (f x) + size (difZ f x v) ≤ b

namespace Dime

/-- Integer exponent. We implement using two naturals (fast arithmetic
under reduction). -/
structure Zed where
  p : Nat
  q : Nat
  deriving Inhabited, Repr

namespace Zed
omit [Zoom]

instance (n : Nat) : OfNat Zed n := ⟨⟨n, 0⟩⟩
def val (a : Zed) : Int := a.p - (a.q : Int)
def ofInt (i : Int) : Zed := ⟨i.toNat, (-i).toNat⟩

def neg (a : Zed) : Zed := ⟨a.q, a.p⟩
instance : Neg Zed := ⟨neg⟩

def add (a b : Zed) : Zed := ⟨Nat.add a.p b.p, Nat.add a.q b.q⟩
def mul (a : Zed) (n : Nat) : Zed := ⟨Nat.mul a.p n, Nat.mul a.q n⟩

def join (a b : Zed) : Zed :=
  -- a + max (b-a) 0
  ⟨Nat.add a.p (Nat.sub (Nat.add b.p a.q) (Nat.add a.p b.q)), a.q⟩

lemma val_ofInt (i : Int) : (ofInt i).val = i := by simp only [ofInt, val]; omega
lemma val_neg (a : Zed) : a.neg.val = -a.val := by simp [neg, val]
lemma val_add (a b : Zed) : (a.add b).val = a.val + b.val := by
  change (↑(a.p + b.p) : Int) - ↑(a.q + b.q) = _
  unfold val
  omega

lemma val_mul (a : Zed) (n : Nat) : (a.mul n).val = a.val * n := by
  change (↑(a.p * n) : Int) - ↑(a.q * n) = _
  simp only [Nat.cast_mul, val, sub_mul]

lemma val_join (a b : Zed) : (a.join b).val = max a.val b.val := by
  change (↑(a.p + ((b.p + a.q) - (a.p + b.q))) : Int) - a.q = _
  unfold val
  omega

lemma val_zero : (0 : Zed).val = 0 := rfl

end Zed

/-- Four grades of available magnitudes (plus the decimal order). -/
structure Grade where
  x : Zed
  y : Zed
  z : Zed
  w : Zed
  d : Zed
  deriving Inhabited, Repr

/-- Four units, chosen so they're ≥ 1. -/
structure Board where
  x : K
  y : K
  z : K
  w : K
  x1 : 1 ≤ x
  y1 : 1 ≤ y
  z1 : 1 ≤ z
  w1 : 1 ≤ w

namespace Grade

def zip (f : Zed → Zed → Zed) (i j : Grade) : Grade :=
  ⟨f i.x j.x, f i.y j.y, f i.z j.z, f i.w j.w, f i.d j.d⟩

def map (f : Zed → Zed) (i : Grade) : Grade :=
  ⟨f i.x, f i.y, f i.z, f i.w, f i.d⟩

instance : Add Grade := ⟨zip Zed.add⟩
instance : Neg Grade := ⟨map Zed.neg⟩
instance : Max Grade := ⟨zip Zed.join⟩

def decade (d : Int) : Grade := ⟨0, 0, 0, 0, .ofInt d⟩
instance (d : Nat) : OfNat Grade d := ⟨decade d⟩

def fits (i j : Grade) : Bool :=
  decide (i.x.val ≤ j.x.val) && decide (i.y.val ≤ j.y.val) && decide (i.z.val ≤ j.z.val) &&
    decide (i.w.val ≤ j.w.val) && decide (i.d.val ≤ j.d.val)

/-- Add two magnitudes with a digit of slack. -/
def both (i j : Grade) := max i j + 1

/-- Multiple of an exponent. -/
def times (i : Grade) (n : Nat) := i.map (·.mul n)

-- Very small *artificial* exponent for zero.

def abyss : Grade :=
  let d : Zed := -1000000000000000000
  ⟨d, d, d, d, d⟩

end Grade

namespace Board
variable (b : Board)

def tick (i : Grade) : K := b.x ^ i.x.val * b.y ^ i.y.val * b.z ^ i.z.val * b.w ^ i.w.val * 10 ^ i.d.val

lemma xp : 0 < b.x := one_pos.trans_le b.x1
lemma yp : 0 < b.y := one_pos.trans_le b.y1
lemma zp : 0 < b.z := one_pos.trans_le b.z1
lemma wp : 0 < b.w := one_pos.trans_le b.w1

lemma pos (i : Grade) : 0 < b.tick i :=
  mul_pos (mul_pos (mul_pos (mul_pos (zpow_pos b.xp _) (zpow_pos b.yp _))
    (zpow_pos b.zp _)) (zpow_pos b.wp _)) (zpow_pos (by norm_num) _)

lemma decade (d : Int) : b.tick (Grade.decade d) = 10 ^ d := by
  simp [tick, Grade.decade, Zed.val_ofInt, Zed.val_zero]
lemma zero : b.tick 0 = 1 := (b.decade 0).trans (zpow_zero _)
lemma one : b.tick 1 = 10 := (b.decade 1).trans (zpow_one _)

lemma add (i j : Grade) : b.tick (i + j) = b.tick i * b.tick j := by
  change b.tick (i.zip Zed.add j) = _
  simp only [tick, Grade.zip, Zed.val_add]
  rw [zpow_add₀ b.xp.ne', zpow_add₀ b.yp.ne', zpow_add₀ b.zp.ne',
    zpow_add₀ b.wp.ne', zpow_add₀ (by norm_num : (10 : K) ≠ 0)]
  karith

lemma neg (i : Grade) : b.tick (-i) = (b.tick i)⁻¹ := by
  change b.tick (i.map _) = _
  simp only [tick, Grade.map, Zed.val_neg, zpow_neg, mul_inv]

lemma times (i : Grade) (n) : b.tick (i.times n) = b.tick i ^ n := by
  simp [tick, Grade.times, Grade.map, Zed.val_mul, zpow_mul, mul_pow]

lemma fits {i j} (h : Grade.fits i j = true) : b.tick i ≤ b.tick j := by
  simp only [Grade.fits, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hx, hy⟩, hz⟩, hw⟩, hd⟩ := h
  have term {x : K} {m n : Int} (p : 1 ≤ x) (h : m ≤ n) : 0 ≤ x ^ m ∧ x ^ m ≤ x ^ n :=
    ⟨(zpow_pos (one_pos.trans_le p) _).le, zpow_le_zpow_right₀ p h⟩
  have step {a b c d : K} (p : 0 ≤ a ∧ a ≤ b) (q : 0 ≤ c ∧ c ≤ d) :
      0 ≤ a * c ∧ a * c ≤ b * d :=
    ⟨mul_nonneg p.1 q.1, mul_le_mul p.2 q.2 q.1 (p.1.trans p.2)⟩
  exact (step (step (step (step (term b.x1 hx) (term b.y1 hy))
    (term b.z1 hz)) (term b.w1 hw)) (term (by norm_num) hd)).2

lemma both (i j) : b.tick i + b.tick j ≤ b.tick (Grade.both i j) := by
  rw [Grade.both, add, one]
  have a : b.tick i ≤ b.tick (max i j) := by
    apply b.fits
    change i.fits (i.zip Zed.join j) = true
    simp [Grade.fits, Grade.zip, Zed.val_join]
  have c : b.tick j ≤ b.tick (max i j) := by
    apply b.fits
    change j.fits (i.zip Zed.join j) = true
    simp [Grade.fits, Grade.zip, Zed.val_join]
  karith [a, c, b.pos (max i j)]

end Board

end Dime

/-! ## Unscaled calculus -/
section
variable {X Y : Type} [Pouch X] [Pouch Y] {x : X} {a b : K}

namespace Cost
variable {f g : X → Y}

lemma mono (h : Cost x f a) (hab : a ≤ b) : Cost x f b :=
  ⟨h.hol, fun v hv => (h.sum v hv).trans hab⟩

variable [GenericTheory]

lemma const {c : Y} (hc : size c ≤ b) : Cost x (fun _ => c) b :=
  ⟨HolAt.const _, by simp only [difZ_const, Cart.size_zero, add_zero]; exact fun _ _ => hc⟩

lemma val (h : Cost x f a) : size (f x) ≤ a :=
  (le_add_of_nonneg_right (Cart.size_nonneg _)).trans
    (h.sum 0 (by rw [Cart.size_zero]; exact zero_le_one))

lemma dif (h : Cost x f a) (v : X) (hv : size v ≤ 1) : size (difZ f x v) ≤ a :=
  (le_add_of_nonneg_left (Cart.size_nonneg _)).trans (h.sum v hv)

lemma nonneg (h : Cost x f a) : 0 ≤ a := (Cart.size_nonneg _).trans h.val

omit [GenericTheory] in
lemma make (hh : HolAt f x) (hv : size (f x) ≤ b / 2)
    (hd : ∀ v : X, size v ≤ 1 → size (difZ f x v) ≤ b / 2) :
    Cost x f b :=
  ⟨hh, fun v h => (add_le_add hv (hd v h)).trans_eq (add_halves _)⟩

omit [GenericTheory] in
lemma congr (h : Cost x f a) (e : f =ᶠ[nhdsZ x] g) : Cost x g a :=
  ⟨h.hol.congr e, fun v hv => (by
    rw [← difZ_congr e, ← of_eventually_nhdsZ e]
    exact h.sum v hv)⟩

variable [ArcTheory]

lemma neg (h : Cost x f a) : Cost x (fun z => -f z) a := by
  refine ⟨h.hol.neg, fun v hv => ?_⟩
  rw [(h.hol.hasDifZ v).neg.difZ, Cart.size_neg, Cart.size_neg]
  exact h.sum v hv

lemma add (h : Cost x f a) (k : Cost x g b) : Cost x (fun z => f z + g z) (a + b) := by
  refine ⟨h.hol.add k.hol, fun v hv => ?_⟩
  rw [((h.hol.hasDifZ v).add (k.hol.hasDifZ v)).difZ]
  refine (add_le_add (Cart.size_add_le ..) (Cart.size_add_le ..)).trans ?_
  karith [h.sum v hv, k.sum v hv]

lemma smul {c : X → K} (h : Cost x c a) (k : Cost x g b) :
    Cost x (fun z => c z • g z) (a * b) := by
  refine ⟨h.hol.smul k.hol, fun v hv => ?_⟩
  rw [((h.hol.hasDifZ v).smul (k.hol.hasDifZ v)).difZ]
  refine (add_le_add le_rfl (Cart.size_add_le ..)).trans ?_
  rw [Cart.size_smul, Cart.size_smul, Cart.size_smul, ← Cart.size_k, ← Cart.size_k]
  have := mul_le_mul (h.sum v hv) (k.sum v hv)
    (add_nonneg (Cart.size_nonneg _) (Cart.size_nonneg _)) h.nonneg
  karith [this, Cart.size_nonneg (difZ c x v) * Cart.size_nonneg (difZ g x v)]

lemma mul {c d : X → K} (h : Cost x c a) (k : Cost x d b) :
    Cost x (fun z => c z * d z) (a * b) := h.smul k

lemma pow {c : X → K} (h : Cost x c a) (n : ℕ) : Cost x (fun z => c z ^ n) (a ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact const (by simp [Cart.size_k])
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul h

lemma inv {c : X → K} (h : Cost x c a) (p : 0 < b) (l : b ≤ |c x|) :
    Cost x (fun z => (c z)⁻¹) (a * b⁻¹ * b⁻¹) := by
  have ne := abs_pos.mp (p.trans_le l)
  refine ⟨h.hol.inv ne, fun v hv => ?_⟩
  rw [((h.hol.hasDifZ v).inv ne).difZ]
  simp only [Cart.size_k, abs_inv, abs_div, abs_neg, abs_pow]
  calc
    _ = (size (c x) + size (difZ c x v)) * |c x|⁻¹ * |c x|⁻¹ := by
      rw [Cart.size_k, Cart.size_k, add_mul, mul_inv_cancel₀ (p.trans_le l).ne']
      ring
    _ ≤ _ := by
      have r := inv_anti₀ p l
      have q := inv_nonneg.mpr (p.trans_le l).le
      exact mul_le_mul (mul_le_mul (h.sum v hv) r q h.nonneg) r q
        (mul_nonneg h.nonneg (inv_nonneg.mpr p.le))

end Cost
end

/-! ## Core rules -/

namespace Dime

/-- A cost estimate at a grade. -/
def Paid {X Y : Type} [Pouch X] [Pouch Y]
    (b : Board) (x : X) (f : X → Y) (i : Grade) : Prop := Cost x f (b.tick i)

/-- Lower bound. -/
def Below (b : Board) (c : K) (i : Grade) : Prop := b.tick i ≤ c

/-- Absolute value lower bound. -/
def Under (b : Board) (c : K) (i : Grade) : Prop := b.tick i ≤ |c|

variable {b : Board} {i j : Grade} {c d : K}

lemma Below.pos (h : Below b c i) : 0 < c := (b.pos _).trans_le h
lemma Under.abs_pos (h : Under b c i) : 0 < |c| := (b.pos _).trans_le h
lemma Under.ne (h : Under b c i) : c ≠ 0 := _root_.abs_pos.mp h.abs_pos

lemma Below.under (h : Below b c i) : Under b c i := le_trans h (le_abs_self _)

lemma Below.map (h : Below b c i) (h' : c ≤ d) : Below b d i := le_trans h h'
lemma Below.map_abs (h : Below b c i) (h' : c ≤ |d|) : Under b d i := le_trans h h'

lemma Below.mul (h : Below b c i) (k : Below b d j) : Below b (c * d) (i + j) := by
  unfold Below
  rw [b.add]
  exact mul_le_mul h k (b.pos _).le h.pos.le

lemma Below.pow (h : Below b c i) (n : ℕ) : Below b (c ^ n) (i.times n) := by
  unfold Below
  rw [b.times]
  exact pow_le_pow_left₀ (b.pos _).le h n

lemma Below.inv [GenericTheory] (h : Below b c i)
    (k : Paid b (0 : K) (fun _ => c) j) : Below b (c⁻¹) (-j) := by
  unfold Below
  rw [b.neg]
  simpa only [one_div] using one_div_le_one_div_of_le h.pos
    (le_trans (by rw [Cart.size_k]; exact le_abs_self _)
      (Cost.val k))

lemma Below.div (h : Below b (c * d⁻¹) i) : Below b (c / d) i := by rw [div_eq_mul_inv]; exact h

lemma Below.abs (h : Under b c i) : Below b |c| i := h

lemma Below.tick (h : b.tick i = c) : Below b c i := le_of_eq h

lemma Below.one (b : Board) : Below b 1 0 := le_of_eq b.zero

lemma Below.num (b : Board) (n d : Nat) (h : decide (10 ^ d ≤ n) = true) :
    Below b n (Grade.decade d) := by
  rw [Below, b.decade, zpow_natCast]
  exact_mod_cast of_decide_eq_true h

def expIdx (sign : Bool) (e : Nat) : Int := if sign then -e else e

private lemma sci (n : Nat) (s : Bool) (e : Nat) :
    (OfScientific.ofScientific n s e : K) = n * 10 ^ expIdx s e := by
  cases s <;> simp [NNRatCast.ofScientific_eq_ite, expIdx, div_eq_mul_inv]

lemma Below.scientific (b : Board) (n : Nat) (s : Bool) (e d : Nat)
    (h : decide (10 ^ d ≤ n) = true) :
    Below b (OfScientific.ofScientific n s e) (Grade.decade d + Grade.decade (expIdx s e)) := by
  rw [sci]
  exact (Below.num b n d h).mul (Below.tick (b.decade _))

section
open scoped PairLift
variable {X Y : Type} [Pouch X] [Pouch Y] {x : X}
    {f g : X → Y}

lemma Paid.cost (h : Paid b x f i) : Cost x f (b.tick i) := h

lemma Paid.congr (h : Paid b x f i) (e : f =ᶠ[nhdsZ x] g) : Paid b x g i := h.cost.congr e

lemma Paid.fits (h : Paid b x f i) (d : Below b c j) (e : i.fits j = true) : Cost x f c :=
  h.cost.mono ((b.fits e).trans d)

variable [GenericTheory]

lemma Paid.fits_size {y : Y} (h : Paid b (0 : K) (fun _ => y) i) (d : Below b c j)
    (e : i.fits j = true) : size y ≤ c :=
  (h.fits d e).val

lemma Paid.fits_abs (h : Paid b (0 : K) (fun _ => d) i) (l : Below b c j)
    (e : i.fits j = true) : |d| ≤ c :=
  Cart.size_k d ▸ h.fits_size l e

lemma Paid.fits_le (h : Paid b (0 : K) (fun _ => d) i) (l : Below b c j)
    (e : i.fits j = true) : d ≤ c :=
  le_trans (le_abs_self _) (h.fits_abs l e)

lemma Paid.upper (h : Paid b (0 : K) (fun _ => c) i) : c ≤ b.tick i :=
  le_trans (le_abs_self _) (Cart.size_k c ▸ h.cost.val)

lemma Paid.hint (h : Cost x f c) (k : Paid b (0 : K) (fun _ => c) i) : Paid b x f i :=
  h.mono k.upper

lemma Paid.hint_val {W : Type} [Pouch W] (w : W) (h : Cost x f c)
    (k : Paid b (0 : K) (fun _ => c) i) : Paid b w (fun _ => f x) i :=
  Cost.const (h.val.trans k.upper)

lemma Paid.hint_size (x : X) {y : Y} (h : size y ≤ c) (k : Paid b (0 : K) (fun _ => c) i) :
    Paid b x (fun _ => y) i :=
  Cost.const (h.trans k.upper)

lemma Paid.hint_abs (x : X) (h : |d| ≤ c) (k : Paid b (0 : K) (fun _ => c) i) :
    Paid b x (fun _ => d) i :=
  .hint_size x (by rw [Cart.size_k]; exact h) k

lemma Paid.tick (x : X) (h : b.tick i = c) : Paid b x (fun _ => c) i :=
  Cost.const (by rw [Cart.size_k, ← h, abs_of_pos (b.pos i)])

lemma Paid.one (b : Board) (x : X) : Paid b x (fun _ => (1 : K)) 0 :=
  Paid.tick x b.zero

lemma Paid.zero (b : Board) (x : X) : Paid b x (fun _ => (0 : Y)) Grade.abyss :=
  Cost.const (by rw [Cart.size_zero]; exact (b.pos _).le)

lemma Paid.diag : Paid b x (fun y => f y - f y) Grade.abyss := by
  simp only [sub_self]
  exact Paid.zero b x

lemma Paid.num (b : Board) (x : X) (n d : Nat) (h : decide (n ≤ 10 ^ d) = true) :
    Paid b x (fun _ => (n : K)) (Grade.decade d) := by
  apply Cost.const
  rw [b.decade, zpow_natCast, Cart.size_k, abs_of_nonneg (Nat.cast_nonneg n)]
  exact_mod_cast of_decide_eq_true h

variable [ArcTheory]

lemma Paid.add (h : Paid b x f i) (k : Paid b x g j) :
    Paid b x (fun y => f y + g y) (i.both j) :=
  (h.cost.add k.cost).mono (b.both i j)

lemma Paid.neg (h : Paid b x f i) :
    Paid b x (fun y => -f y) i :=
  h.cost.neg

lemma Paid.sub (h : Paid b x f i) (k : Paid b x g j) :
    Paid b x (fun y => f y - g y) (i.both j) := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

variable {a t : X → K}

lemma Paid.smul (h : Paid b x a i) (k : Paid b x f j) :
    Paid b x (fun y => a y • f y) (i + j) := by
  rw [Paid, b.add]
  exact h.cost.smul k.cost

lemma Paid.mul (h : Paid b x a i) (k : Paid b x t j) :
    Paid b x (fun y => a y * t y) (i + j) := h.smul k

lemma Paid.pow (n : ℕ) (h : Paid b x a i) :
    Paid b x (fun y => a y ^ n) (i.times n) := by
  rw [Paid, b.times]
  exact h.cost.pow n

lemma Paid.scientific (b : Board) (x : X) (n : Nat) (s : Bool) (e d : Nat)
    (h : decide (n ≤ 10 ^ d) = true) :
    Paid b x (fun _ => (OfScientific.ofScientific n s e : K))
      (Grade.decade d + Grade.decade (expIdx s e)) := by
  simp only [sci]
  exact (Paid.num b x n d h).mul (Paid.tick x (b.decade _))

lemma Paid.inv (h : Paid b x a i) (k : Under b (a x) j) :
    Paid b x (fun y => (a y)⁻¹) (i + -j + -j) := by
  rw [Paid, b.add, b.add, b.neg]
  exact h.cost.inv (b.pos _) k

omit [GenericTheory] [ArcTheory] in
lemma Paid.div (h : Paid b x (fun y => a y * (t y)⁻¹) i) :
    Paid b x (fun y => a y / t y) i := by simpa only [div_eq_mul_inv]

omit [GenericTheory] in
lemma close (h : HolAt a x) (p : a x ≠ 0) : ∀ᶠ y in nhdsZ x, |a y - a x| < |a x| := by
  obtain ⟨d, l⟩ := exists_low p
  exact (h.contAtZ.tendsto.eventually (eventually_high_nhdsZ d)).mono fun _ h => h.abs_lt l

omit [GenericTheory] in
lemma germ_ne (h : HolAt a x) (p : a x ≠ 0) : ∀ᶠ y in nhdsZ x, a y ≠ 0 :=
  (close h p).mono fun y h he => by rw [he, zero_sub, abs_neg] at h; exact lt_irrefl _ h

omit [GenericTheory] in
lemma germ_pos (h : HolAt a x) (p : 0 < a x) : ∀ᶠ y in nhdsZ x, 0 < a y :=
  (close h p.ne').mono fun y h => by pairlift [h, p]

/-! Difference rules -/

variable {f' g' : X → Y} {a' t' : X → K} {k l m : Grade}

lemma Paid.addDiff (h : Paid b x (fun y => f y - f' y) i)
    (k : Paid b x (fun y => g y - g' y) j) :
    Paid b x (fun y => (f y + g y) - (f' y + g' y)) (i.both j) :=
  (h.add k).congr (Filter.Eventually.of_forall fun _ => by beta_reduce; abel)

lemma Paid.negDiff (h : Paid b x (fun y => f y - f' y) i) :
    Paid b x (fun y => -f y - -f' y) i :=
  h.neg.congr (Filter.Eventually.of_forall fun _ => by beta_reduce; abel)

lemma Paid.subDiff (h : Paid b x (fun y => f y - f' y) i)
    (k : Paid b x (fun y => g y - g' y) j) :
    Paid b x (fun y => (f y - g y) - (f' y - g' y)) (i.both j) := by
  simpa only [sub_eq_add_neg] using h.addDiff k.negDiff

lemma Paid.first (h : Paid b x (fun y => f y - f' y) i) (w : Paid b x f' k) :
    Paid b x f (i.both k) := by simpa only [sub_add_cancel] using h.add w

def mixGrade (i j k l : Grade) := (i + l).both (i.both k + j)

lemma Paid.smulDiff (h : Paid b x (fun y => a y - a' y) i)
    (w : Paid b x (fun y => f y - f' y) j)
    (ha : Paid b x a' k) (hf : Paid b x f' l) :
    Paid b x (fun y => a y • f y - a' y • f' y) (mixGrade i j k l) := by
  refine ((h.smul hf).add ((h.first ha).smul w)).congr ?_
  exact Filter.Eventually.of_forall fun _ => by beta_reduce; rw [smul_sub, sub_smul]; abel

lemma Paid.mulDiff (h : Paid b x (fun y => a y - a' y) i)
    (w : Paid b x (fun y => t y - t' y) j)
    (ha : Paid b x a' k) (ht : Paid b x t' l) :
    Paid b x (fun y => a y * t y - a' y * t' y) (mixGrade i j k l) :=
  h.smulDiff w ha ht

lemma Paid.powDiff2 (h : Paid b x (fun y => a y - a' y) i)
    (ha : Paid b x a' k) :
    Paid b x (fun y => a y ^ 2 - a' y ^ 2) (mixGrade i i k k) := by
  simp only [pow_two]
  exact h.mulDiff h ha ha

lemma Paid.invDiff (h : Paid b x (fun y => a y - a' y) i) (ha : Paid b x a' k)
    (d : Under b (a x) j) (d' : Under b (a' x) l) :
    Paid b x (fun y => (a y)⁻¹ - (a' y)⁻¹)
      (i + (i.both k + -j + -j) + (k + -l + -l)) := by
  refine ((h.neg.mul ((h.first ha).inv d)).mul (ha.inv d')).congr ?_
  filter_upwards [germ_ne (h.first ha).cost.hol d.ne, germ_ne ha.cost.hol d'.ne] with y hy hy'
  field_simp
  karith

omit [GenericTheory] [ArcTheory] in
lemma Paid.divDiff (h : Paid b x (fun y => a y * (t y)⁻¹ - a' y * (t' y)⁻¹) i) :
    Paid b x (fun y => a y / t y - a' y / t' y) i := by simpa only [div_eq_mul_inv]

end

end Dime

end
end

/-! ## Inference

A small directed solver. For a `Paid`, `Below` or `Under` term, with all
arguments supplied except the grade itself, build a proof for *some*
grade. Read off that grade expression for the next step.
Finally the exponents are compared with a componentwise
check.
-/

namespace Dime
open Ultra ZoomCalc

meta section
open Lean Meta

/-! ### Rule selection

Rules are lemmas proving one grade consequence, using arbitrary previously
built proofs of grade consequences. We find the rule by the head of the
term being estimated. For errors we can look into subtraction and find
a common head.

This is deterministic: backtracking is only to get a rule that actually
matches (then we're committed). Additionally the tactic takes explicit
"hints", already-proved bounds (not rules); these have priority.
-/

structure Key where
  mode : Name
  diff : Bool
  -- For wildcards allow any head.
  head : Option (Name × Nat)
  deriving BEq, Hashable, Inhabited

abbrev Table := Std.HashMap Key (List Name)

/-- Rules declared in later files (e.g. for matrix operations). -/
initialize ext : SimpleScopedEnvExtension (Key × Name) Table ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun t (k, n) => t.alter k fun r => some (n :: r.getD [])
  }

def norm (p : Expr) : Expr := p.consumeMData.headBeta.consumeMData

-- body to match on; may have one loose bvar for cost

def body (p : Expr) : Expr :=
  if p.getAppFn.isConstOf ``Paid then norm (mkApp p.appArg! (.bvar 0)) else norm p.appArg!

def sym? (p : Expr) := p.getAppFn.constName?.map (·, p.getAppNumArgs)

def diff? (p : Expr) : Option (Expr × Expr) := do
  guard (p.isAppOfArity ``HSub.hSub 6)
  let x := norm (p.getArg! 4)
  let y := norm (p.getArg! 5)
  return (x, y)

/-- Add an inference rule. With `diff`, use when pricing a difference. -/
scoped syntax (name := dimeRule) &"dime_rule" (ppSpace &"diff")? : attr
attribute [macro dimeRule] Attributes.qualified

def getKey (diff : Bool) (decl : Name) : CoreM Key := do
  let mut p := (← getConstInfo decl).type
  while p.isForall do p := p.bindingBody!
  let some mode := p.getAppFn.constName? | throwError "dime: missing mode"
  unless #[``Paid, ``Below, ``Under].contains mode && p.getAppNumArgs ≥ 2 do
    throwError "dime: expected grade rule"
  let mut x := body (p.appFn!.liftLooseBVars 0 1)
  if diff then
    unless x.isAppOfArity ``HSub.hSub 6 do throwError "dime: expected difference"
    x := norm x.appArg!
  return ⟨mode, diff, sym? x⟩

initialize Attributes.register {
  name := ``dimeRule
  descr := "dime rule"
  add := fun decl stx kind => do
    let `(attr| dime_rule $[diff%$d]?) := stx | throwError "dime_rule"
    ext.add ((← getKey d.isSome decl), decl) kind
}

def table : CoreM Table := do
  let mut t := ext.getState (← getEnv)
  let add (t : Table) (n : Name) (d : Bool) : CoreM Table := do
    return t.alter (← getKey d n) fun r => some (n :: r.getD [])
  for n in #[``Paid.add, ``Paid.neg, ``Paid.sub, ``Paid.smul, ``Paid.mul, ``Paid.pow,
             ``Paid.div, ``Paid.inv,
             ``Below.mul, ``Below.pow, ``Below.inv, ``Below.div, ``Below.abs,
             ``Below.under] do
    t ← add t n false
  for n in #[``Paid.addDiff, ``Paid.negDiff, ``Paid.subDiff, ``Paid.smulDiff,
             ``Paid.mulDiff, ``Paid.powDiff2, ``Paid.divDiff, ``Paid.invDiff] do
    t ← add t n true
  return t

/-- Which lemma, and any extra arguments to fix (numbered from
the end of the binder list). -/
structure Use where
  rule : Name
  fixups : List (Nat × Expr) := []

/-- Second argument of difference hint; if open, record binder type. -/
structure Recover where
  arg : Expr
  dom? : Option Expr

structure Input where
  recover : Std.HashMap UInt64 (List Recover) := {}
  table : Table
  -- map mode and body fingerprint to hint-based rule; for costs, body may have bvar
  hints : Std.HashMap (Name × UInt64) (List Use) := {}

structure State where
  prints : Std.HashMap Expr UInt64 := {}
  -- none cached while building to detect cycles
  cache : Std.HashMap Expr (Option (Expr × Expr)) := {}

abbrev M := StateRefT State MetaM

/-- Rough fingerprint using mostly explicit arguments. -/
partial def fingerprint (e : Expr) : M UInt64 := withIncRecDepth do
  let e := norm e
  if let some h := (← get).prints[e]? then return h
  checkSystem "dime fingerprint"
  let f := e.getAppFn
  let (n, t) ←
    if let some name := f.constName? then pure (hash name, (← getConstInfo name).type)
    else pure (hash f, mkSort .zero)
  let mut n := n
  let mut t := t
  for a in e.getAppArgs do
    if !t.isForall || t.binderInfo == .default then
      n := mixHash n (← fingerprint a)
    if t.isForall then t := t.bindingBody!
  modify fun s => { s with prints := s.prints.insert e n }
  return n

def push (i : Input) (mode : Name) (b : Expr) (rule : Name) (idx : Nat) (h : Expr)
    (dom? : Option Expr := none) : M Input := do
  let mut i := i
  if mode == ``Paid then
    if let some (x, y) := diff? (norm b) then
      if x.hasLooseBVars || !y.hasLooseBVars then
        let k ← fingerprint x
        if k != (← fingerprint y) then
          let item : Recover := ⟨y, if y.hasLooseBVars then dom? else none⟩
          i := { i with recover := i.recover.alter k fun r => some (item :: r.getD []) }
  let k := (mode, ← fingerprint b)
  return { i with hints := i.hints.alter k fun r => some (⟨rule, [(idx, h)]⟩ :: r.getD []) }

partial def read (i : Input) (h : Expr) : M Input := withIncRecDepth do
  checkSystem "dime read"
  let t := norm (← instantiateMVars (← inferType h))
  if t.hasMVar then throwError "dime: incomplete hint type"
  match_expr (meta := false) t with
  | And _ _ =>
    let j ← read i (mkProj ``And 1 h)
    read j (mkProj ``And 0 h)
  | Eq _ x y =>
    unless x.isAppOf ``Board.tick do throwError "dime: expected tick on left ({x})"
    let j ← push i ``Paid y ``Paid.tick 0 h
    push j ``Below y ``Below.tick 0 h
  | Cost _ _ _ _ _ _ _ _ =>
    let f := t.appFn!.appArg!
    let x := t.appFn!.appFn!.appArg!
    let j ← push i ``Paid (mkApp f x) ``Paid.hint_val 1 h
    push j ``Paid (mkApp f (.bvar 0)) ``Paid.hint 1 h (some (← inferType x))
  | LE.le _ _ x y =>
    let x := norm x
    let y := norm y
    if x.isApp && x.isAppOf ``Cart.size then
      push i ``Paid x.appArg! ``Paid.hint_size 1 h
    else if x.isApp && x.isAppOf ``_root_.abs then
      push i ``Paid x.appArg! ``Paid.hint_abs 1 h
    else if y.isApp && y.isAppOf ``_root_.abs then
      push i ``Under y.appArg! ``Below.map_abs 0 h
    else
      push i ``Below y ``Below.map 0 h
  | _ =>
    let name := t.getAppFn.constName?.getD .anonymous
    unless isStructure (← getEnv) name do throwError "dime: invalid hint type {t}"
    let mut j := i
    let n := (getStructureCtor (← getEnv) name).numFields
    for k in [:n] do
      j ← read j (mkProj name (n - 1 - k) h)
    return j

/-- Decimal exponent for literal upper or lower bound. -/
def decimal (up : Bool) (n : Nat) : Nat :=
  let k := (toString n).length - 1
  if up && n > 10 ^ k then k + 1 else k

def numeral (up : Bool) (e : Expr) : Option Use := do
  let rule n sci :=
    let name :=
      if up then (if sci then ``Paid.scientific else ``Paid.num)
      else if sci then ``Below.scientific else ``Below.num
    ⟨name, [(if sci then 4 else 2, mkRawNatLit n), (1, mkRawNatLit (decimal up n))]⟩
  match_expr (meta := false) e with
  | OfNat.ofNat _ n _ =>
    let n ← n.rawNatLit?
    if n == 0 then
      guard up
      return {rule := ``Paid.zero}
    else if n == 1 then
      return {rule := if up then ``Paid.one else ``Below.one}
    else return rule n false
  | OfScientific.ofScientific _ _ m _ _ => return rule (← m.rawNatLit?) true
  | _ => none

def fetch (t : Table) (mode : Name) (diff : Bool) (e : Expr) : List Use :=
  let fixed := (sym? e).map (fun k => t.getD ⟨mode, diff, some k⟩ [])
  let any := t.getD ⟨mode, diff, none⟩ []
  (fixed.getD [] ++ any).map fun n => { rule := n }

initialize expandExt : SimpleScopedEnvExtension Name NameSet ←
  registerSimpleScopedEnvExtension { initial := {}, addEntry := NameSet.insert }

/-- Let dime expand saturated applications as its ordinary rule.
Also expands under same-head subtraction for costs if there's no
dedicated difference rule or recovery to use. Definitions should
be exposed, nonrecursive and not require zeta reduction. -/
scoped syntax (name := dimeExpand) &"dime_expand" : attr
attribute [macro dimeExpand] Attributes.qualified

initialize Attributes.register {
  name := ``dimeExpand
  descr := "dime expand"
  add := fun decl _ kind => expandExt.add decl kind
}

def delta? (e : Expr) : M (Option Expr) := do
  let .const n us := e.getAppFn | return none
  unless (expandExt.getState (← getEnv)).contains n do return none
  let info ← getConstInfo n
  if e.getAppNumArgs != info.type.getNumHeadForalls then return none
  return info.value?.map fun v =>
    norm (mkAppN (v.instantiateLevelParams info.levelParams us) e.getAppArgs)

def expandBody? (up : Bool) (e : Expr) : M (Option Expr) := do
  if up then
    if let some (x, y) := diff? e then
      if x.getAppFn == y.getAppFn then
        if let some x ← delta? x then
          if let some y ← delta? y then return some (mkApp2 e.appFn!.appFn! x y)
  delta? e

def expand? (p : Expr) : M (Option Expr) := do
  if p.isAppOf ``Under then return none
  let up := p.isAppOf ``Paid
  let some e ← expandBody? up (body p) | return none
  let mut arg := e
  if up then arg := mkLambda `y .default (← inferType p.appFn!.appArg!) arg
  return some (.app p.appFn! arg)

def candidates (p : Expr) (i : Input) (expand : Bool) : M (List Use) := do
  let mode := p.getAppFn.constName!
  let e := body p
  let hints := i.hints.getD (mode, ← fingerprint e) []
  let up := mode == ``Paid
  let num := if up || mode == ``Below then (numeral up e).toList else []
  let mut diff := []
  if up then
    if let some (x, y) := diff? e then
      if x.getAppNumArgs == y.getAppNumArgs && x.getAppFn == y.getAppFn then
        diff := fetch i.table mode true x
      else if x.isApp && y.isApp then
        if (← fingerprint x.appArg!) == (← fingerprint y.appArg!) then
          -- Also try wildcard difference rules at a common index.
          diff := (i.table.getD ⟨mode, true, none⟩ []).map fun n => { rule := n }
      if (← fingerprint x) == (← fingerprint y) then
        diff := { rule := ``Paid.diag } :: diff
    for r in i.recover.getD (← fingerprint e) [] do
      let y := mkLambda `y .default (r.dom?.getD (← inferType p.appFn!.appArg!)) r.arg
      diff := diff ++ [⟨``Paid.first, [(3, y)]⟩]
  return hints ++ num ++ diff ++ if expand then [] else fetch i.table mode false e

/-! ### Matching -/

def same (m e : Expr) : MetaM Bool := do
  if !(← isDefEqGuarded (← instantiateMVars (← inferType m)) (← inferType e)) then return false
  isDefEqGuarded (← instantiateMVars m) e

/-- To improve matching of operations on functions (especially
projections), instantiate head function variables by abstracting a
single binder. Pattern and target bodies may have one loose bvar. -/
partial def grab (p t dom : Expr) : MetaM Bool := withIncRecDepth do
  if !p.hasExprMVar then return true
  checkSystem "dime grab"
  let p := norm p
  let t := norm t
  if let .mvar m := p.getAppFn then
    let n := p.getAppNumArgs
    if n != 0 && p.getArg! 0 == Expr.bvar 0 then
      if t.getAppNumArgs + 1 < n then return false
      let f := mkLambda `y .default dom (t.getBoundedAppFn (n - 1))
      return ← same (.mvar m) f
  if let some c := p.getAppFn.constName? then
    if t.isAppOfArity c p.getAppNumArgs then
      let mut ty := (← getConstInfo c).type
      for a in p.getAppArgs, b in t.getAppArgs do
        if (!ty.isForall || ty.binderInfo == .default) && !(← grab a b dom) then return false
        if ty.isForall then ty := ty.bindingBody!
  return true

/-- Set up matching application to graded prefix, or a final application
to goal if board provided. -/
def matchRule (p : Expr) (u : Use) (board? : Option Expr := none) :
    MetaM (Option (Expr × Expr × Array Expr)) :=
  withImplicit do
    let f ← mkConstWithFreshMVarLevels u.rule
    let t ← inferType f
    let (xs, bis, res) ← forallMetaBoundedTelescope t t.getNumHeadForalls
    for (idx, e) in u.fixups do
      if idx >= xs.size || !(← same xs[xs.size - 1 - idx]! e) then return none
    if let some b := board? then
      for x in xs do
        if (← inferType x).isAppOf ``Board then
          if !(← same x b) then return none
    let pat := if board?.isSome then res else res.appFn!
    if p.isAppOf ``Paid then
      -- domain = X in Paid prefix (determine via x argument)
      let dom ← inferType p.appFn!.appArg!
      if !(← grab (body pat) (body p) dom) then return none
    if !(← isDefEqGuarded (← instantiateMVars pat) p) then return none
    for x in xs, bi in bis do
      if bi.isInstImplicit && !(← x.mvarId!.isAssigned) then
        let .some c ← trySynthInstance (← instantiateMVars (← inferType x)) | return none
        if !(← same x c) then return none
    return some (mkAppN f xs, res, xs)

def showGrade (g : Expr) : MetaM String := do
  let cs ← [``Grade.x, ``Grade.y, ``Grade.z, ``Grade.w, ``Grade.d].mapM fun proj => do
    let z := mkApp (mkConst proj) g
    let some p ← getNatValue? (← whnf (mkApp (mkConst ``Zed.p) z)) | return "?"
    let some q ← getNatValue? (← whnf (mkApp (mkConst ``Zed.q) z)) | return "?"
    return toString ((p : Int) - q)
  return "⟨" ++ String.intercalate "," cs ++ "⟩"

/-- Solve proof-valued parameters, filling in grade variables
along the way. The other allowed constraints are computation of Boolean
equalities, for which we use definitional equality. -/
def finish (recursor : Expr → M (Expr × Expr)) (xs : Array Expr) : M Unit := do
  for x in xs do
    unless ← x.mvarId!.isAssigned do
      let target ← instantiateMVars (← inferType x)
      if target.isAppOf ``Paid || target.isAppOf ``Below || target.isAppOf ``Under then
        let (proof, grade) ← recursor target.appFn!
        unless ← same target.appArg! grade do
          throwError "dime: incompatible grade at {target}"
        -- Recursion has already checked the graded prefix; avoid a second
        -- possibly expensive instance defeq.
        if ← x.mvarId!.isAssigned then
          unless ← same x proof do throwError "dime: match failed at {target}"
        else x.mvarId!.assign proof
      else if target.isAppOfArity ``Eq 3 then
        unless ← same x (← mkEqRefl target.appArg!) do
          let lhs := target.appFn!.appArg!
          if lhs.isAppOfArity ``Grade.fits 2 then
            let l ← showGrade lhs.appFn!.appArg!
            let r ← showGrade lhs.appArg!
            throwError "dime: grade comparison failed: {l} ≤ {r}"
          throwError "dime: numerical or grade comparison failed: {target}"
  for x in xs do
    if !(← x.mvarId!.isAssigned) then
      throwError "dime: couldn't fill {← instantiateMVars (← inferType x)}"

partial def build (i : Input) (p : Expr) : M (Expr × Expr) := withIncRecDepth do
  if p.hasMVar then throwError "dime: incomplete prefix {p}"
  if let some z := (← get).cache[p]? then
    let some answer := z | throwError "dime: cycle at {p}"
    return answer
  checkSystem "dime solver"
  modify fun s => { s with cache := s.cache.insert p none }
  let exp ← expand? p
  let candidates ← candidates p i exp.isSome
  for u in candidates do
    let some (pf, res, xs) ← matchRule p u | continue
    finish (build i) xs
    let pf ← instantiateMVars pf
    if pf.hasMVar then throwError "dime: unresolved variables in proof"
    let answer := (pf, ← instantiateMVars res.appArg!)
    modify fun s => { s with cache := s.cache.insert p (some answer) }
    return answer
  if let some p' := exp then
    let answer ← build i p'
    modify fun s => { s with cache := s.cache.insert p (some answer) }
    return answer
  throwError "dime: no rule matching {p}; tried {candidates.map (·.rule)}"

/-! ### Top-level tactic -/

partial def finishGoal (i : Input) (b goal : Expr) : M Expr := withIncRecDepth do
  let goal := norm goal
  if goal.isAppOfArity ``And 2 then
    checkSystem "dime conjunction"
    let l := goal.appFn!.appArg!
    let r := goal.appArg!
    return mkApp4 (mkConst ``And.intro) l r (← finishGoal i b l) (← finishGoal i b r)
  if !(goal.isAppOf ``Cost) then
    if let some name := goal.getAppFn.constName? then
      if isStructure (← getEnv) name then
        checkSystem "dime structure"
        let ctor := getStructureCtor (← getEnv) name
        unless goal.getAppNumArgs == ctor.numParams do throwError "dime: indexed structure"
        let mut e := mkAppN (mkConst ctor.name goal.getAppFn.constLevels!) goal.getAppArgs
        let mut t ← inferType e
        for _ in [:ctor.numFields] do
          let a ← finishGoal i b t.bindingDomain!
          e := .app e a
          t := t.bindingBody!.instantiate1 a
        return e
  let n ← match_expr goal with
  | Cost _ _ _ _ _ _ _ _ => pure ``Paid.fits
  | LE.le _ _ x _ =>
    let x := norm x
    if x.isAppOf ``Cart.size then pure ``Paid.fits_size
    else if x.isAppOf ``_root_.abs then pure ``Paid.fits_abs
    else pure ``Paid.fits_le
  | LT.lt _ _ _ _ => pure ``Below.pos
  | _ => throwError "dime: invalid goal"
  let some (pf, _, xs) ← matchRule goal {rule := n} (some b) | throwError "dime: invalid goal shape"
  finish (build i) xs
  return pf

def prove (b goal : Expr) (hs : Array Expr) : MetaM Expr := do
  if goal.hasMVar || b.hasMVar then throwError "dime: no metavariables"
  let act : M Expr := do
    let mut i : Input := { table := ← table }
    for h in hs.reverse do
      if h.hasMVar then throwError "dime: metavariable in hint"
      i ← read i h
    finishGoal i b goal
  let pf ← instantiateMVars (← act.run' {})
  if pf.hasMVar then throwError "dime: unresolved variables"
  return pf

/-- Bound first-order costs or sizes by monomial budgets.
See module docs for usage and limitations. -/
scoped syntax (name := dime) &"dime " term:arg " [" term,* "]" : tactic

open Elab Tactic

elab_rules : tactic
| `(tactic| dime $b [$hs,*]) => withMainContext do
  let b ← elabTerm b none
  let hs ← hs.getElems.mapM fun h => elabTerm h none
  let m ← getMainGoal
  let b ← instantiateMVars b
  let hs ← hs.mapM instantiateMVars
  let goal ← instantiateMVars (← m.getType)
  let pf ← withNewMCtxDepth <| prove b goal hs
  m.assign pf
  replaceMainGoal []

end
end Dime

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Lode
