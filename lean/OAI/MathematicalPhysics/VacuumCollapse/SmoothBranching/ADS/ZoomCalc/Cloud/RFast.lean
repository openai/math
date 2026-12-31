module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Cloud.ExteriorBaseCloud
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseComplex

/-!
# Fast solver for signed tropical arithmetic in clouds

`rfast [h, k, ...]` proves a proposition given proof terms as hints. No
automatic hypothesis search. For arithmetic on families of zoom scalars
(`Base.Cloud`). A specialized and often faster alternative to `rgrow`
(`Base.RGrow`), with different, quite restricted logic. Designed for dense
calculations, e.g., tracking orders of vanishing *and* orientation through
maps that needn't be smooth at a limit point.

```lean
open ADS.ZoomCalc ADS.ZoomCalc.Cloud
variable [Overcast] (x y z : HK)

example (h : x ≺ᶜ y) : x + y ≐ᶜ y ∧ Fell (0 < (x+y)*y) := by rfast [h]

example (h : x ≺ᶜ₀ y) (k : y ≲ᶜ x*y) (l : y ≲ᶜ 1) :
    Fell (x = 0 ∧ y = 0) := by rfast [h, k, l]

example (hx : Fell (0 < x)) (h : y ≲ᶜ x^20)
    (k : z ≐ᶜ x*x.sqrt + y^2) : y/z ≲ᶜ x^18*x.sqrt := by rfast [hx, h, k]
```

## Input

* `[Overcast]`; inside a drop binder all `K` terms use the zoom
  given by these instances.
* Goals and hints: cloud growth (`CBound`, `CSame`, `CStrict`, `CLittle`),
  or `Fell` of comparisons (`=`, `≠`, order on `K`).
  Also `∧`, `∨`, `¬` (inside or outside `Fell`), `True`/`False` (outside).
  Proposition aliases: the parser can unfold reducible definitions at the
  head (e.g., an `abbrev` for a conjunction).
* `K` arithmetic: `+ - * / ⁻¹ ^`, abs, min, max, `K.sqrt`, numerals,
  decimals. Only literal natural exponents. Other scalars treated as atoms.
* Parser is syntactic with β reduction. Use exact types, ordinary notation,
  conventional instances, consistent atoms, no metavariables. No attempt
  to unify atoms up to δ or ζ (we do try merging definitionally equal
  atoms differing in implicit or proof arguments); spell operations directly,
  not via aliases. Avoid expensive definitional equalities and large literals.
* Intended for *small* arithmetic problems (prefer a sequence of them over
  giving many hints together). Search can be exponential e.g. in the number
  of sums; also keep expressions small as *trees*. There's even a hard limit
  of 512 symbols (including compound symbols).

## Abstraction

Think of keeping just magnitude (growth class) and sign of every scalar
subexpression. Positive literals all look like 1. Products, division
(total), min, max, sqrt, etc., behave as expected. Addition is multivalued:
if same magnitude but opposite signs, summing can give **any** smaller
or equal magnitude (either sign), even zero. A comparison of scalars is
via sign of their difference. So e.g. `x ≤ y` may not follow from
`x ≤ z` and `z ≤ y`, and `1 ≤ 2` won't work.

Thus, good for bounds on products or on sums where cancellation is
forbidden (or fine). No exact ring algebra; generally doesn't relate
different expressions that happen to be equal (this includes different
ways of writing a sum). Exceptions: links a sum or difference with its
swapped version when both occur; knows `x-x`.

On search failure we can report a candidate assignment in these approximate
rules. It's a debugging aid for selecting hints; not a disproof of your
goal! It's a list of symbols (for notation see `pair`, `many`, etc. below),
each either zero or with a sign and rational log-magnitude (formal, larger
for faster growth).

## Code

First the logic of signed dominance edges at the heart of the abstraction,
including lemmas for translating inputs and certifying contradictions.
Then metaprogramming: simplex over ℚ for magnitudes, Gaussian elimination
over 𝔽₂ for signs, propagation of support, and propositional search,
building direct proof terms.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Cloud.RFast

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

variable [Overcast]

/-- `HK` with an explicit binder, so our internal proof terms don't acquire η-expansions. -/
abbrev R := (i : Drop) → @K (@Overcast.zoom _ i)

/-! ## Representation of expressions

Every scalar is a monomial: built by multiplication, natural powers, unit, atoms.
Atoms include e.g. sums (not in general themselves monomials in their operands).
These defs give canonical syntax for arithmetic. -/

def un : R := fun _ => 1
def pair (x y : R) : R := fun i => x i * y i
def pwr (x : R) (n : Nat) : R := fun i => x i ^ n

def diff (x y : R) : R := fun i => x i - y i
def plus (x y : R) : R := fun i => x i + y i
def ratio (x y : R) : R := fun i => x i / y i
def recip (x : R) : R := fun i => (x i)⁻¹
def opp (x : R) : R := fun i => -x i
def lo (x y : R) : R := fun i => min (x i) (y i)
def hi (x y : R) : R := fun i => max (x i) (y i)
def mag (x : R) : R := fun i => |x i|
def root (x : R) : R := fun i => K.sqrt (x i)

def nil : R := fun _ => 0
def many (n : Nat) : R := fun _ => ((n+2 : Nat) : K)
def deci (m : Nat) (s : Bool) (e : Nat) : R := fun _ => OfScientific.ofScientific m s e

/-! ## Edges

The solver works on formulas built by ∧ and ∨ from
`Live x` (nonvanishing) and two kinds of directed edge from x to y.

* `Big s x y`: If x is live then y is too, and dominates x
  (strict if the bit s is set).
* `Ink s x y`: If x is live then y is too, and their signs agree
  (disagree if s).

In search we maintain a growing set of known supports ("live" atoms).
Each edge activates when all atoms of its source monomial have support;
it grants support to the target atoms, and contributes to either
a linear system of inequalities on log-magnitudes (formally), or a mod-two
linear system on signs. Contradictions are certified simply by multiplication.
-/

def Live (x : R) := Fell (fun {i} => x i ≠ 0)

structure Ahead (s : Bool) (x y : R) : Prop where
  target : Live y
  bound : CBound @x @y
  strict : s = true → CStrict @x @y

def Big (s : Bool) (x y : R) := Live x → Ahead s x y

def Tint (s : Bool) (x : R) := Fell (fun {i} => if s then x i < 0 else 0 < x i)

def Ink (s : Bool) (x y : R) := Live x → Tint s (pair x y)

section
variable {x y a b : R} {s : Bool}

/-! ### Support propagation -/

theorem liveUn : Live un := Fell.of_forall one_ne_zero

theorem liveZero : Live (pwr x 0) := Fell.of_forall (by intro i; simp [pwr])

theorem livePair (hx : Live x) (hy : Live y) : Live (pair x y) :=
  (hx.and hy).mono fun h => mul_ne_zero h.1 h.2

theorem livePow (n : Nat) (hx : Live x) : Live (pwr x n) :=
  hx.mono fun h => pow_ne_zero _ h

theorem liveFst (h : Live (pair x y)) : Live x := h.mono left_ne_zero_of_mul

theorem liveSnd (h : Live (pair x y)) : Live y := h.mono right_ne_zero_of_mul

theorem liveBase (n : Nat) (h : Live (pwr x (n+1))) : Live x :=
  h.mono fun e hx => e (by simp [pwr, hx])

theorem tintLive (h : Tint s x) : Live x := h.mono (by
  intro i h
  split at h
  exact h.ne
  exact h.ne')

/-! ### Products of active edges -/

private theorem bound_mul (h : CBound @x @y) (k : CBound @a @b) :
    CBound @(pair x a) @(pair y b) := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨d, hd, k⟩ := k
  refine ⟨c*d, mul_pos hc hd, (h.and k).mono ?_⟩
  intro i e
  rw [pair, pair, abs_mul, abs_mul, map_mul, mul_mul_mul_comm]
  exact mul_le_mul e.1 e.2 (abs_nonneg _) ((abs_nonneg _).trans e.1)

private theorem strict_keep (h : CStrict @x @y) (k : Live b) :
    CStrict @(pair x b) @(pair y b) := by
  refine strict_iff.mpr fun c hc => ((strict_iff.mp h c hc).and k).mono ?_
  intro i e
  rw [pair, pair, abs_mul, abs_mul, ← mul_assoc]
  exact mul_lt_mul_of_pos_right e.1 (abs_pos.mpr e.2)

private theorem strict_keep' (h : CStrict @a @b) (k : Live y) :
    CStrict @(pair y a) @(pair y b) := by
  have sw (u : R) : pair y u = pair u y := funext fun _ => mul_comm _ _
  rw [sw, sw]
  exact strict_keep h k

end

theorem aheadMul (s t : Bool) (x y a b : R) (h : Ahead s x y) (k : Ahead t a b) :
    Ahead (s || t) (pair x a) (pair y b) :=
  ⟨livePair h.target k.target, bound_mul h.bound k.bound,
   fun e => (Bool.or_eq_true _ _ |>.mp e).elim
     (fun l => (bound_mul (CBound.refl @x) k.bound).trans_strict
       (strict_keep (h.strict l) k.target))
     (fun r => (bound_mul h.bound (CBound.refl @a)).trans_strict
       (strict_keep' (k.strict r) h.target))⟩

theorem aheadPow (s : Bool) (x y : R) (n : Nat) (h : Ahead s x y) :
    Ahead s (pwr x (n+1)) (pwr y (n+1)) := by
  induction n with
  | zero =>
    have p (a : R) : pwr a 1 = a := funext fun _ => pow_one _
    simpa only [p]
  | succ n ih =>
    have p (a : R) : pwr a (n+1+1) = pair (pwr a (n+1)) a := funext fun _ => pow_succ ..
    rw [p, p]
    simpa using aheadMul _ _ _ _ _ _ ih h

theorem tintMul (s t : Bool) (x y : R) (h : Tint s x) (k : Tint t y) :
    Tint (s ^^ t) (pair x y) := (h.and k).mono (by
  intro i h
  cases s <;> cases t
  · exact mul_pos h.1 h.2
  · exact mul_neg_of_pos_of_neg h.1 h.2
  · exact mul_neg_of_neg_of_pos h.1 h.2
  · exact mul_pos_of_neg_of_neg h.1 h.2)

/-! ### Normalization certificates

Canonical monomial: right-associated product of powers of distinct atoms
(sorted), ending in the unit. `Join` merges two such; `Red` converts a raw
monomial raised to any power. -/

def Join (a b c : R) := pair a b = c

theorem leftUnit (x : R) : Join un x x := funext fun _ => one_mul _
theorem rightUnit (x : R) : Join x un x := funext fun _ => mul_one _

theorem moveL (d a b c : R) (h : Join a b c) :
    Join (pair d a) b (pair d c) := by
  cases h
  exact funext fun _ => mul_assoc ..

theorem moveR (d a b c : R) (h : Join a b c) :
    Join a (pair d b) (pair d c) := by
  cases h
  exact funext fun _ => mul_left_comm ..

theorem moveBoth (x : R) (m n : Nat) (a b c : R) (h : Join a b c) :
    Join (pair (pwr x m) a) (pair (pwr x n) b) (pair (pwr x (m+n)) c) := by
  cases h
  exact funext fun i => by simp only [pwr, pair, pow_add]; exact mul_mul_mul_comm ..

def Red (n : Nat) (x y : R) := pwr x n = y

theorem redZero (x : R) : Red 0 x un := funext fun _ => pow_zero _

theorem redUn (n : Nat) : Red n un un := funext fun _ => one_pow _

theorem redAtom (x : R) (n : Nat) : Red n x (pair (pwr x n) un) :=
  Eq.symm (rightUnit _)

theorem redPow (x y : R) (n k : Nat) (h : Red (k*n) x y) :
    Red n (pwr x k) y := by
  cases h
  exact funext fun _ => (pow_mul ..).symm

theorem redMul (x y a b c : R) (n : Nat) (f : Red n x a) (g : Red n y b) (h : Join a b c) :
    Red n (pair x y) c := by
  cases f
  cases g
  cases h
  exact funext fun _ => mul_pow ..

private theorem Red.eq {x y : R} (h : Red 1 x y) : x = y := by
  cases h
  exact funext fun _ => (pow_one _).symm

def Bright (x : R) := ∀ i, 0 ≤ x i

theorem brightUn : Bright un := fun _ => zero_le_one

theorem brightPow (x : R) (k : Nat) (a : R) (h : Bright a) :
    Bright (pair (pwr x (k+k)) a) :=
  fun i => mul_nonneg ((show Even (k+k) from ⟨k, rfl⟩).pow_nonneg _) (h i)

theorem aheadFalse (x y z : R) (h : Ahead true x y) (f : Red 1 x z) (g : Red 1 y z) :
    False := by
  rw [f.eq, g.eq] at h
  exact h.strict rfl (CBound.refl _)

theorem tintFalse (x z : R) (h : Tint true x) (f : Red 1 x z) (g : Bright z) : False := by
  rw [f.eq] at h
  obtain ⟨i, e⟩ := h.exists
  exact (g i).not_gt e

/-! ## Input lemmas

The parser translates asserted propositions (or their negations) into
the edge language. Conclusion syntax matters: built from Live/Big/Ink,
True/False by ∧ and ∨. -/

/-! ### Growth -/

theorem bound (x y : R) (h : CBound @x @y) : Big false x y := by
  intro hx
  refine ⟨?_, h, by simp⟩
  obtain ⟨_, _, h⟩ := h
  exact (hx.and h).mono fun e hy =>
    (abs_pos.mpr e.1).not_ge (by simpa [hy] using e.2)

theorem strict (x y : R) (h : CStrict @x @y) : Big true x y ∧ Live y :=
  ⟨fun hx => { bound x y h.bound hx with strict := fun _ => h },
   h.lt.mono fun e => abs_pos.mp ((abs_nonneg _).trans_lt e)⟩

theorem notBound (x y : R) (h : ¬ CBound @x @y) : Big true y x ∧ Live x :=
  strict y x h

theorem notStrict (x y : R) (h : ¬ CStrict @x @y) : Big false y x :=
  bound y x (not_not.mp h)

theorem same (x y : R) (h : CSame @x @y) : Big false x y ∧ Big false y x :=
  ⟨bound _ _ h.1, bound _ _ h.2⟩

theorem notSame (x y : R) (h : ¬ CSame @x @y) :
    (Big true x y ∧ Live y) ∨ (Big true y x ∧ Live x) := by
  by_cases e : CBound @x @y
  · exact .inl (notBound _ _ (fun k => h ⟨e, k⟩))
  · exact .inr (notBound _ _ e)

theorem little (x y : R) (h : CLittle @x @y) : Big true x y := by
  intro hx
  have hy := (bound x y h.bound hx).target
  refine ⟨hy, h.bound, fun _ => strict_iff.mpr fun c hc =>
    ((h (c/2) (half_pos hc)).and hy).mono fun e =>
      e.1.trans_lt (mul_lt_mul_of_pos_right
        (K.real_strictMono (half_lt_self hc)) (abs_pos.mpr e.2))⟩

local notation "∀ᶠ " i ", " p => Fell (fun {i} => p)

private theorem dead {x : R} (h : ¬ Live x) : ∀ᶠ i, x i = 0 :=
  not_not.mp fun k => h (fell_not.mpr k)

theorem notLittle (x y : R) (h : ¬ CLittle @x @y) : Big false y x ∧ Live x :=
  ⟨notStrict x y (fun e => h e.little), Classical.byContradiction fun k =>
    h fun _ hc => (dead k).mono fun e => by
      rw [e, abs_zero]
      exact mul_nonneg (by simpa using K.real_strictMono.monotone hc.le) (abs_nonneg _)⟩

/-! ### Order -/

local notation:max "P₀ " x:max => Ink false x un
local notation:max "N₀ " x:max => Ink true x un
local notation:max "Z₀ " x:max => Big true x x

section
variable {x y : R}

private theorem nonneg (h : ∀ᶠ i, 0 ≤ x i) : P₀ x :=
  fun hx => (h.and hx).mono fun e =>
    mul_pos (lt_of_le_of_ne' e.1 e.2) one_pos

private theorem nonpos (h : ∀ᶠ i, x i ≤ 0) : N₀ x :=
  fun hx => (h.and hx).mono fun e =>
    mul_neg_of_neg_of_pos (lt_of_le_of_ne e.1 e.2) one_pos

private theorem zero (h : ∀ᶠ i, x i = 0) : Z₀ x :=
  fun hx => (fell_not.mp hx h).elim

end

def Delta (x y d : R) := diff y x = d

theorem delta (x y : R) : Delta x y (diff y x) := rfl
theorem deltaL (y : R) : Delta nil y y := funext fun _ => sub_zero _
theorem deltaR (x : R) : Delta x nil (opp x) := funext fun _ => zero_sub _

section
variable (x y d : R) (e : Delta x y d)
include e

theorem le (h : ∀ᶠ i, x i ≤ y i) : P₀ d := by
  cases e
  exact nonneg (h.mono sub_nonneg.mpr)

theorem lt (h : ∀ᶠ i, x i < y i) : P₀ d ∧ Live d := by
  cases e
  exact ⟨le _ _ _ (delta x y) (h.mono le_of_lt), h.mono fun k => (sub_pos.mpr k).ne'⟩

theorem notLT (h : ¬ ∀ᶠ i, x i < y i) : N₀ d := by
  cases e
  exact nonpos ((fell_not.mpr h).mono fun k => sub_nonpos.mpr (not_lt.mp k))

theorem notLE (h : ¬ ∀ᶠ i, x i ≤ y i) : N₀ d ∧ Live d := by
  refine ⟨notLT _ _ _ e (fun k => h (k.mono le_of_lt)), ?_⟩
  cases e
  exact (fell_not.mpr h).mono fun k => (sub_neg.mpr (not_le.mp k)).ne

theorem eq (h : ∀ᶠ i, x i = y i) : Z₀ d := by
  cases e
  exact zero (h.mono fun k => sub_eq_zero.mpr k.symm)

theorem notEq (h : ¬ ∀ᶠ i, x i = y i) : Live d := by
  cases e
  exact (fell_not.mpr h).mono fun k => sub_ne_zero.mpr (Ne.symm k)

end

/-! ### Arithmetic operations

Here `x ⟶ y` is signed dominance (if x is live then y dominates it
and signs agree). `⤏` uses opposite signs; `⬌` and `⤄` indicate both ways.
-/

local notation:50 x:51 " ⟶ " y:51 => (Big false x y ∧ Ink false x y)
local notation:50 x:51 " ⤏ " y:51 => (Big false x y ∧ Ink true x y)
local notation:50 x:51 " ⬌ " y:51 => (x ⟶ y ∧ y ⟶ x)
local notation:50 x:51 " ⤄ " y:51 => (x ⤏ y ∧ y ⤏ x)

section
variable {x y : R}

private theorem posInk (b : Big false x y) (h : ∀ᶠ i, 0 ≤ x i * y i) : x ⟶ y :=
  ⟨b, fun hx =>
    (h.and (livePair hx (b hx).target)).mono fun e => lt_of_le_of_ne' e.1 e.2⟩

private theorem negInk (b : Big false x y) (h : ∀ᶠ i, x i * y i ≤ 0) : x ⤏ y :=
  ⟨b, fun hx =>
    (h.and (livePair hx (b hx).target)).mono fun e => lt_of_le_of_ne e.1 e.2⟩

private theorem sameMag (h : ∀ᶠ i, |x i| = |y i|) :
    Big false x y ∧ Big false y x :=
  same _ _ ⟨.of_le (h.mono le_of_eq), .of_le (h.mono ge_of_eq)⟩

private theorem tie (h : ∀ᶠ i, x i = y i) : x ⬌ y := by
  have b := sameMag (h.mono fun e => congrArg abs e)
  exact ⟨posInk b.1 (h.mono fun e => by rw [e]; exact mul_self_nonneg _),
         posInk b.2 (h.mono fun e => by rw [e]; exact mul_self_nonneg _)⟩

private theorem anti (h : ∀ᶠ i, x i = -y i) : x ⤄ y := by
  have b : Big false x y ∧ Big false y x :=
    sameMag (h.mono fun e => by rw [e, abs_neg])
  exact ⟨negInk b.1 (h.mono fun e => by
           rw [e, neg_mul]; exact neg_nonpos.mpr (mul_self_nonneg _)),
         negInk b.2 (h.mono fun e => by
           rw [e, mul_neg]; exact neg_nonpos.mpr (mul_self_nonneg _))⟩

end

theorem negRule (x : R) : opp x ⤄ x := anti (.of_forall rfl)

theorem absRule (x : R) :
    P₀ (mag x) ∧ Big false (mag x) x ∧ Big false x (mag x) :=
  ⟨nonneg (.of_forall (abs_nonneg _)), sameMag (.of_forall (abs_abs _))⟩

-- Total division. z=x/y lives exactly on joint support:
-- Ink gives one direction and sign, magnitude arcs encode zyy = xy.

local notation:max "QuotRule " z:max x:max y:max =>
  (Ink false z (pair x y) ∧
   Big false (pair (pair z y) y) (pair x y) ∧
   Big false (pair x y) (pair (pair z y) y))

theorem divRule (x y : R) : QuotRule (ratio x y) x y := by
  refine ⟨fun h => h.mono ?_, sameMag (.of_forall ?_)⟩
  · intro i h
    have hx : x i ≠ 0 := fun e => h (by simp [ratio, e])
    have hy : y i ≠ 0 := fun e => h (by simp [ratio, e])
    change 0 < (x i / y i) * (x i * y i)
    rw [mul_comm (x i), ← mul_assoc, div_mul_cancel₀ _ hy]
    exact mul_self_pos.mpr hx
  · intro i
    by_cases h : y i = 0
    · simp [pair, h]
    · simp only [pair, ratio, div_mul_cancel₀ _ h]

theorem invRule (y : R) : QuotRule (recip y) un y := by
  rw [show recip y = ratio un y from funext fun _ => (one_div _).symm]
  exact divRule _ _

theorem sqrtRule (x : R) :
    P₀ (root x) ∧ pair (root x) (root x) ⟶ x ∧
    (N₀ x ∨ Big false x (pair (root x) (root x))) := by
  refine ⟨nonneg (.of_forall (K.sqrt_nonneg _)), ?_⟩
  by_cases h : ∀ᶠ i, 0 ≤ x i
  · have a : pair (root x) (root x) ⬌ x :=
      tie (h.mono fun e => (sq _).symm.trans (K.sq_sqrt e))
    exact ⟨a.1, .inr a.2.1⟩
  · have n : ∀ᶠ i, x i ≤ 0 := (fell_not.mpr h).mono fun e => (not_le.mp e).le
    have d : ¬ Live (root x) :=
      fun e => fell_not.mp e (n.mono K.sqrt_nonpos)
    exact ⟨⟨fun e => (d (liveFst e)).elim, fun e => (d (liveFst e)).elim⟩, .inl (nonpos n)⟩

private theorem unit (x : R) (c : ℝ) (hc : 0 < c) (h : ∀ᶠ i, x i = K.real c) : x ⬌ un := by
  have hp : ∀ᶠ i, 0 < x i := h.mono fun e => by simpa [e] using K.real_strictMono hc
  refine ⟨posInk (bound _ _ ⟨c, hc, ?_⟩) (hp.mono fun e => mul_nonneg e.le zero_le_one),
    posInk (bound _ _ ⟨c⁻¹, inv_pos.mpr hc, ?_⟩) (hp.mono fun e => mul_nonneg zero_le_one e.le)⟩
  · exact (hp.and h).mono fun t => by rw [abs_of_pos t.1, t.2, un, abs_one, mul_one]
  · exact (hp.and h).mono fun t => by
      rw [un, abs_one, abs_of_pos t.1, t.2, ← map_mul, inv_mul_cancel₀ hc.ne', map_one]

theorem zeroRule : Z₀ nil := zero (.of_forall rfl)

theorem natRule (n : Nat) : many n ⬌ un :=
  unit _ (↑(n+2 : Nat)) (by positivity) (.of_forall (map_natCast ..).symm)

open OfScientific in
theorem decPos (m : Nat) (s : Bool) (e : Nat) (h : Nat.ble 1 m = true) :
    deci m s e ⬌ un := by
  refine unit _ (ofScientific m s e) ?_ (.of_forall ?_)
  · have hm : 0 < m := Nat.le_of_ble_eq_true h
    rw [NNRatCast.ofScientific_eq_ite]
    split
    · rw [NNRat.cast_divNat]; positivity
    · push_cast; positivity
  · intro i
    rw [← Rat.cast_ofScientific, map_ratCast, Rat.cast_ofScientific]
    rfl

theorem decZero (m : Nat) (s : Bool) (e : Nat) (h : Nat.ble m 0 = true) : Z₀ (deci m s e) :=
  zero (.of_forall (by
    have hm : m = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_ble_eq_true h)
    intro i
    rw [deci, hm, NNRatCast.ofScientific_eq_ite]
    split <;> simp))

-- For x+y=z, tropical addition: each of the three terms must be
-- dominated by at least one of the other two, with the proper sign.

section
variable {x y z : R}

private theorem larger (h : ∀ᶠ i, z i = x i + y i ∧ |y i| ≤ |x i|) : z ⟶ x := by
  refine posInk (bound _ _ ⟨2, zero_lt_two, h.mono ?_⟩) (h.mono ?_)
  · intro i e
    rw [e.1, map_ofNat, two_mul]
    exact (abs_add_le ..).trans (add_le_add le_rfl e.2)
  · intro i e
    rw [e.1, add_comm]
    rcases le_total 0 (x i) with l|l
    · refine mul_nonneg ?_ l
      rw [← neg_le_iff_add_nonneg]
      simpa only [abs_of_nonneg l] using (abs_le.mp e.2).1
    · refine mul_nonneg_of_nonpos_of_nonpos ?_ l
      rw [← le_neg_iff_add_nonpos_right]
      simpa only [abs_of_nonpos l] using (abs_le.mp e.2).2

private theorem across (h : ∀ᶠ i, z i = x i + y i) : z ⟶ x ∨ z ⟶ y := by
  by_cases l : ∀ᶠ i, |y i| ≤ |x i|
  · exact .inl (larger (h.and l))
  · exact .inr (larger ((h.and (fell_not.mpr l)).mono
      fun e => ⟨e.1.trans (add_comm ..), (not_le.mp e.2).le⟩))

private theorem flip (h : x ⟶ opp y) : x ⤏ y := by
  refine ⟨fun hx => ?_, fun hx => (h.2 hx).mono ?_⟩
  · exact bound x y ((h.1 hx).bound.trans (((negRule y).1.1 (h.1 hx).target).bound)) hx
  · intro i e
    have p : 0 < x i * -y i := e
    rw [mul_neg] at p
    exact neg_pos.mp p

private theorem flank (h : ∀ᶠ i, z i = x i + y i) : x ⤏ y ∨ x ⟶ z := by
  have k : ∀ᶠ i, x i = opp y i + z i :=
    h.mono fun e => by rw [opp, e, add_comm (x _), neg_add_cancel_left]
  exact (across k).imp_left flip

local notation:max "Tri " x:max y:max z:max =>
  ((z ⟶ x ∨ z ⟶ y) ∧ (x ⤏ y ∨ x ⟶ z) ∧ (y ⤏ x ∨ y ⟶ z))

private theorem tri (h : ∀ᶠ i, z i = x i + y i) : Tri x y z :=
  ⟨across h, flank h, flank (h.mono fun e => e.trans (add_comm ..))⟩

theorem addRule (x y : R) : Tri x y (plus x y) := tri (.of_forall rfl)

theorem subRule (x y : R) : Tri (diff x y) y x := tri (.of_forall (sub_add_cancel ..).symm)

end

-- If both syntactic orders occur.

theorem addComm (x y : R) : plus x y ⬌ plus y x := tie (.of_forall (add_comm ..))
theorem subSwap (x y : R) : diff x y ⤄ diff y x := anti (.of_forall (neg_sub ..).symm)
theorem subSelf (x : R) : Z₀ (diff x x) := zero (.of_forall (sub_self _))

-- x ≤ y implies signed dominance when x positive or y negative.

local notation:max "Ordered " x:max y:max => ((N₀ x ∨ x ⟶ y) ∧ (P₀ y ∨ y ⟶ x))

private theorem ordered {x y : R} (h : ∀ᶠ i, x i ≤ y i) : Ordered x y := by
  constructor
  · by_cases l : ∀ᶠ i, x i ≤ 0
    · exact .inl (nonpos l)
    · have t := h.and ((fell_not.mpr l).mono fun e => (not_le.mp e).le)
      exact .inr (posInk
        (bound _ _ (.of_le (t.mono fun e =>
          abs_le_abs_of_nonneg e.2 e.1)))
        (t.mono fun e => mul_nonneg e.2 (e.2.trans e.1)))
  · by_cases l : ∀ᶠ i, 0 ≤ y i
    · exact .inl (nonneg l)
    · have t := h.and ((fell_not.mpr l).mono fun e => (not_le.mp e).le)
      exact .inr (posInk
        (bound _ _ (.of_le (t.mono fun e => by
          rw [abs_of_nonpos e.2, abs_of_nonpos (e.1.trans e.2)]
          exact neg_le_neg e.1)))
        (t.mono fun e => mul_nonneg_of_nonpos_of_nonpos e.2 (e.1.trans e.2)))

private theorem choiceTie {x y z : R} (h : ∀ᶠ i, z i = x i ∨ z i = y i) :
    z ⬌ x ∨ z ⬌ y := (fell_or.mp h).imp tie tie

theorem maxRule (x y : R) :
    (hi x y ⬌ x ∨ hi x y ⬌ y) ∧ Ordered x (hi x y) ∧ Ordered y (hi x y) :=
  ⟨choiceTie (.of_forall (max_choice ..)),
   ordered (.of_forall (le_max_left ..)), ordered (.of_forall (le_max_right ..))⟩

theorem minRule (x y : R) :
    (lo x y ⬌ x ∨ lo x y ⬌ y) ∧ Ordered (lo x y) x ∧ Ordered (lo x y) y :=
  ⟨choiceTie (.of_forall (min_choice ..)),
   ordered (.of_forall (min_le_left ..)), ordered (.of_forall (min_le_right ..))⟩

end -- noncomputable

/-! ### Propositional logic -/

section
variable (p q a b : Prop)

theorem andPos (f : p → a) (g : q → b) (h : p ∧ q) : a ∧ b :=
  ⟨f h.1, g h.2⟩

theorem andNeg (f : ¬p → a) (g : ¬q → b) (h : ¬(p ∧ q)) : a ∨ b := by
  by_cases t : p
  · exact .inr (g fun k => h ⟨t, k⟩)
  · exact .inl (f t)

theorem orPos (f : p → a) (g : q → b) (h : p ∨ q) : a ∨ b := h.imp f g

theorem orNeg (f : ¬p → a) (g : ¬q → b) (h : ¬(p ∨ q)) : a ∧ b :=
  ⟨f (fun t => h (.inl t)), g (fun t => h (.inr t))⟩

theorem notNeg (f : p → a) (h : ¬¬p) : a := f (not_not.mp h)

theorem viaPos (e : p ↔ q) (f : q → a) (h : p) : a := f (e.mp h)
theorem viaNeg (e : p ↔ q) (f : ¬q → a) (h : ¬p) : a := f (fun k => h (e.mpr k))

theorem refl (h : p) : p := h
theorem nTop (h : ¬True) : False := h trivial
theorem nBot (_ : ¬False) : True := trivial

theorem split (h : p ∨ q) (f : ¬p) (g : ¬q) : False := h.elim f g

end
end -- public

meta section

open Lean Meta

def call (n : Name) (args : Array Expr) := mkAppN (mkConst n) args

/-- Builder: instantiate the implicit cloud parameter. -/
structure Sky where
  val : Expr
deriving Inhabited

def Sky.app (s : Sky) (n : Name) (args : Array Expr) :=
  mkAppN (mkApp (mkConst n) s.val) args

/-! ## Parser

Inputs are proofs of propositions to assert (typically some hypotheses and
the negation of the goal). Output: their translations over edge logic, plus
the rules contributed by the atoms introduced.

Translate scalar expressions to definitionally equal monomial expressions
(head symbols `pair`, `pwr`, `un` or atoms; shared across inputs by syntax).
-/

namespace Parser

structure Context where
  sky : Sky
  drop : Expr

structure Info where
  atoms : Canonicalizer.State := {}
  ruled : Std.HashSet Expr := {}
  rules : Array Expr := #[]
  scalars : Std.HashMap Expr Expr := {}
  props : Std.HashMap (Expr × Bool) (Expr × Expr) := {}

abbrev M := ReaderT Context (StateRefT Info MetaM)

def checkEq (x y : Expr) : M Unit := do
  unless ← isDefEq x y do
    throwError "rfast: nonstandard input ({x} vs {y})"

/-- Normalize β and remove metadata, including inside larger atoms. -/
def clean (e : Expr) : CoreM Expr := do
  let dirty x := Expr.isMData x || x.isHeadBetaTarget
  if (e.find? dirty).isNone then return e
  Core.transform e (post := fun x =>
    return if x.isHeadBetaTarget then .visit x.headBeta else .done x.consumeMData)

/-- Close over the drop (for operands parsed under the binder). -/
def wrap (x : Expr) : M Expr := do
  return mkLambda `i .default (mkConst ``Drop) (x.abstract #[(← read).drop])

def add (z proof : Expr) : M Expr := do
  modify fun t =>
    if t.ruled.contains z then t
    else { t with ruled := t.ruled.insert z, rules := t.rules.push proof }
  return z

def op (ctor rule : Name) (args : Array Expr) : M Expr := do
  let s := (← read).sky
  add (s.app ctor args) (s.app rule args)

/-- x + y or x - y. If both orders occur, use one tropical relation,
then relate the two terms. -/
def sum (sub : Bool) (x y : Expr) : M Expr := do
  let s := (← read).sky
  let ctor := if sub then ``diff else ``plus
  let z := s.app ctor #[x, y]
  if sub && x == y then add z (s.app ``subSelf #[x])
  else if (← get).ruled.contains (s.app ctor #[y, x]) then
    add z (s.app (if sub then ``subSwap else ``addComm) #[x, y])
  else op ctor (if sub then ``subRule else ``addRule) #[x, y]

def isK (a : Expr) := a.isAppOfArity ``K 1

def literal? (x : Expr) := x.rawNatLit? <|> x.nat?

partial def scalar (a : Expr) : M Expr := withIncRecDepth do
  checkSystem "rfast"
  if let some x := (← get).scalars[a]? then return x
  let x ← go a
  modify fun t => {t with scalars := t.scalars.insert a x}
  return x
where
  go (a : Expr) : M Expr := do
    let s := (← read).sky
    match_expr (meta := false) a with
    | HAdd.hAdd α β _ _ x y =>
      if isK α && isK β then return ← sum false (← scalar x) (← scalar y)
    | HSub.hSub α β _ _ x y =>
      if isK α && isK β then return ← sum true (← scalar x) (← scalar y)
    | HMul.hMul α β _ _ x y =>
      if isK α && isK β then return s.app ``pair #[← scalar x, ← scalar y]
    | HDiv.hDiv α β _ _ x y =>
      if isK α && isK β then return ← op ``ratio ``divRule #[← scalar x, ← scalar y]
    | HPow.hPow α β _ _ x y =>
      if isK α && β.isConstOf ``Nat then
        if let some n := literal? y then return s.app ``pwr #[← scalar x, mkRawNatLit n]
    | Max.max _ _ x y => return ← op ``hi ``maxRule #[← scalar x, ← scalar y]
    | Min.min _ _ x y => return ← op ``lo ``minRule #[← scalar x, ← scalar y]
    | Neg.neg _ _ x => return ← op ``opp ``negRule #[← scalar x]
    | Inv.inv _ _ x => return ← op ``recip ``invRule #[← scalar x]
    | abs _ _ _ x => return ← op ``mag ``absRule #[← scalar x]
    | K.sqrt _ x => return ← op ``root ``sqrtRule #[← scalar x]
    | OfNat.ofNat _ n _ =>
      if let some k := n.rawNatLit? then
        if k == 0 then return ← op ``nil ``zeroRule #[]
        if k == 1 then return s.app ``un #[]
        return ← op ``many ``natRule #[mkRawNatLit (k-2)]
    | OfScientific.ofScientific _ _ m b e =>
      if b.isConstOf ``true || b.isConstOf ``false then
        if let (some n, some k) := (literal? m, literal? e) then
          let args := #[mkRawNatLit n, b, mkRawNatLit k]
          let proof := s.app (if n == 0 then ``decZero else ``decPos) args
          return ← add (s.app ``deci args) (mkApp proof (← mkEqRefl (mkConst ``true)))
    | _ => pure ()
    let (a, atoms) ← (canon a).run (s := (← get).atoms)
    modify fun t => {t with atoms}
    let x ← wrap a
    checkEq (← inferType x) (s.app ``R #[])
    return x

def difference (x y : Expr) : M (Expr × Expr) := do
  let s := (← read).sky
  if x.isAppOf ``nil then return (y, s.app ``deltaL #[y])
  if y.isAppOf ``nil then return (← op ``opp ``negRule #[x], s.app ``deltaR #[x])
  return (← sum true y x, s.app ``delta #[x, y])

def unfoldProp (p : Expr) : M Expr := do
  let some q ← withReducible (unfoldDefinition? p)
    | throwError "rfast: unrecognized proposition: {p}"
  clean q

/-- Translate at a given polarity. Returns the new proposition and a
proof of implication (from p or ¬p). Input expected clean. -/
partial def translate (p : Expr) (neg : Bool) : M (Expr × Expr) := withIncRecDepth do
  if let some v := (← get).props[(p, neg)]? then return v
  checkSystem "rfast"
  let f ← go p neg
  let t ← inferType f
  checkEq t.bindingDomain! (if neg then mkNot p else p)
  let v := (t.bindingBody!, f)
  modify fun w => {w with props := w.props.insert (p, neg) v}
  return v
where
  go (p : Expr) (neg : Bool) : M Expr := do
    let s := (← read).sky
    let i := (← read).drop
    let body (x : Expr) := (mkApp x i).headBeta
    let growth n m x y : M Expr := do
      return s.app (if neg then m else n) #[← scalar (body x), ← scalar (body y)]
    let binary n m x y : M Expr := do
      let (a, f) ← translate x neg
      let (b, g) ← translate y neg
      return call (if neg then m else n) #[x, y, a, b, f, g]
    match_expr (meta := false) p with
    | CBound _ x y => growth ``bound ``notBound x y
    | CSame _ x y => growth ``same ``notSame x y
    | CStrict _ x y => growth ``strict ``notStrict x y
    | CLittle _ x y => growth ``little ``notLittle x y
    | And x y => binary ``andPos ``andNeg x y
    | Or x y => binary ``orPos ``orNeg x y
    | Not x =>
      let (a, f) ← translate x (!neg)
      if neg then return call ``notNeg #[x, a, f] else return f
    | True => return if neg then mkConst ``nTop else call ``refl #[p]
    | False => return if neg then mkConst ``nBot else call ``refl #[p]
    | Fell q => fell (body q) neg
    | _ => return (← translate (← unfoldProp p) neg).2

  fell (p : Expr) (neg : Bool) : M Expr := do
    let cmp n m x y : M Expr := do
      let a ← scalar x
      let b ← scalar y
      let (d, h) ← difference a b
      return (← read).sky.app (if neg then m else n) #[a, b, d, h]
    let via name (args : Array Expr) : M Expr := do
      let e := call name (← args.mapM wrap)
      let t ← inferType e
      let (a, f) ← translate (← clean t.appArg!) neg
      return call (if neg then ``viaNeg else ``viaPos) #[t.getArg! 0, t.appArg!, a, e, f]
    match_expr (meta := false) p with
    | Eq _ x y => cmp ``eq ``notEq x y
    | LE.le _ _ x y => cmp ``le ``notLE x y
    | GE.ge _ _ x y => cmp ``le ``notLE y x
    | LT.lt _ _ x y => cmp ``lt ``notLT x y
    | GT.gt _ _ x y => cmp ``lt ``notLT y x
    | Not x => via ``fell_not #[x]
    | Ne _ x y => via ``fell_not #[← mkEq x y]
    | And x y => via ``fell_and #[x, y]
    | Or x y => via ``fell_or #[x, y]
    | _ =>
      let q := call ``Fell #[← wrap (← unfoldProp p)]
      return (← translate q neg).2

def hint (h : Expr) : M Expr := do
  let p ← instantiateMVars (← inferType h)
  unless ← isProp p do throwError "rfast: expected proof, got {h}"
  let (_, f) ← translate (← clean p) false
  return mkApp f h

def parse (s : Sky) (hs : Array Expr) : MetaM (Array Expr) :=
  withLocalDeclD `i (mkConst ``Drop) fun i => do
    let todo : M _ := hs.mapM hint
    let (xs, w) ← (todo ⟨s, i⟩).run {}
    return xs ++ w.rules

end Parser

/-! ## Sparse simplex (magnitudes)

The magnitude problem is homogeneous: inequalities and strict inequalities
on linear forms in the logs of absolute values (formal; no actual logs).
On finite systems over ℚ we can scale so every strict comparison has margin
at least 1. Use a feasibility-only dual simplex to test for conflict.

* One unrestricted variable per atom and one nonnegative slack per asserted
  comparison. Introduce slack as y - x - strict for comparison x ≤ y or x < y.
* Tableau row: 0 = constant + linear form. Integer coefficients; basic variable
  has negative coefficient. All nonbasic assigned zero.
* A basic slack with negative row constant is infeasible. Pivot it out
  (Bland order; any unrestricted variable pivoted in will never leave).
* If no pivot: row says a *nonnegative combination* of slacks equals
  a negative constant identically. Thus a certificate involving at least one
  strict inequality. -/

/-- Sparse integer vector as sorted list of nonzero entries. -/
abbrev V := List (Nat × Int)

def negV (v : V) : V := v.map fun (i, a) => (i, -a)

def scale (c : Int) (v : V) : V :=
  if c == 0 then [] else if c == 1 then v else v.map fun (i, a) => (i, a*c)

partial def addV : V → V → V
  | [], w => w
  | v, [] => v
  | (i, a)::v, (j, b)::w =>
    if i < j then (i, a) :: addV v ((j, b)::w)
    else if i > j then (j, b) :: addV ((i, a)::v) w
    else
      let r := addV v w
      if a+b == 0 then r else (i, a+b)::r

def coeff (i : Nat) : V → Int
  | [] => 0
  | (j, b)::v => if i > j then coeff i v else if i == j then b else 0

namespace LP

def primitive (v : V) : V :=
  let g := v.foldl (fun a p => a.gcd p.2.natAbs) (0 : Nat)
  if g <= 1 then v else v.map fun (i, a) => (i, a/g)

/-- Eliminate basic variable i from v using its row w, up to positive scaling. -/
def elim (v : V) (i : Nat) (w : V) : V :=
  let c := coeff i v
  if c == 0 then v else primitive (addV (scale (-coeff i w) v) (scale c w))

structure Board where
  /-- 0 = constant column index; 1..size-1 = atom columns.
  Slack column index = size plus active edge number. -/
  size : Nat
  /-- Row for each basic column (nonbasic: empty). -/
  rows : Array V
deriving Inhabited

def start (size : Nat) : Board := ⟨size, Array.replicate size []⟩

-- Reserve a slot even when adding a sign edge (not used in LP).

def skip (b : Board) : Board := ⟨b.size, b.rows.push []⟩

def push (b : Board) (diff : V) (strict : Bool) : Board :=
  let v := (if strict then (0, -1)::diff else diff) ++ [(b.rows.size, -1)]
  let v := diff.foldl (fun v (i, _) =>
    if b.rows[i]!.isEmpty then v else elim v i b.rows[i]!) v
  ⟨b.size, b.rows.push v⟩

def value (b : Board) (i : Nat) : Rat :=
  let r := b.rows[i]!
  if r.isEmpty then 0 else Rat.divInt (coeff 0 r) (-coeff i r)

/-- Test a (possibly strict) inequality at the current valuation. -/
def satisfied (b : Board) (diff : V) (strict : Bool) : Bool :=
  let d := diff.foldl (fun x (i, a) => x + a * value b i) (0 : Rat)
  if strict then d > 0 else d >= 0

def violation (b : Board) : Option Nat := Id.run do
  for i in [b.size:b.rows.size] do
    if coeff 0 b.rows[i]! < 0 then return some i
  return none

def pivot (b : Board) (i j : Nat) (r : V) : Board :=
  let rest := b.rows.set! i []
  ⟨b.size, (rest.map fun v => elim v j r).set! j r⟩

/-- Return feasible tableau, or certificate: active indices with positive weights. -/
def solve (board : Board) : CoreM (Except (List (Nat × Nat)) Board) := do
  let mut b := board
  repeat
    checkSystem "rfastLP"
    let some i := violation b | return .ok b
    let r := b.rows[i]!
    if let some (j, a) := r.find? (fun (j, c) => j != 0 && (j < b.size || c > 0)) then
      b := pivot b i j (if a > 0 then negV r else r)
    else
      -- drop negative constant
      return .error (r.tail.map fun (k, c) => (k-b.size, c.natAbs))

end LP

/-! ## Gaussian elimination (signs) -/

namespace Signs

/-- Bitset equations; constant in bit 0. Pivot on largest set bit.
Along with each equation, provenance bitset indexing active (sign) edges. -/
abbrev Rows := Array (Nat × Nat)

def start (size : Nat) : Rows := Array.replicate size (0, 0)

partial def positions (v : Nat) (xs : List Nat := []) : List Nat :=
  if v == 0 then xs else
    let i := v.log2
    positions (v ^^^ (1 <<< i)) (i::xs)

partial def insert (rows : Rows) (v h : Nat) : Except (List Nat) Rows :=
  if v == 0 then .ok rows
  else if v == 1 then .error (positions h)
  else
    let i := v.log2
    let (w, k) := rows[i]!
    if w == 0 then .ok (rows.set! i (v, h))
    else insert rows (v ^^^ w) (h ^^^ k)

/-- Test at current model (free columns set to zero). -/
partial def satisfied (rows : Rows) (v : Nat) : Bool :=
  if v < 2 then v == 0 else
    let i := v.log2
    let w := rows[i]!.1
    satisfied rows (v ^^^ (if w == 0 then (1 <<< i) else w))

def bits (v : V) (odd : Bool) : Nat :=
  v.foldl (fun n (i, c) =>
    if c.natAbs % 2 == 1 then n ^^^ (1 <<< i) else n) odd.toNat

end Signs

/-! ## Representation for the search -/

inductive MulView where
  | atom
  | unit
  | prod (x y : Expr)
  | power (x : Expr) (k : Nat)

/-- Our monomial syntax uses exclusively raw Nat literals for exponents. -/
def view (e : Expr) : MulView :=
  if e.isAppOf ``pair then .prod (e.getArg! 1) e.appArg!
  else if e.isAppOf ``pwr then .power (e.getArg! 1) e.appArg!.rawNatLit?.get!
  else if e.isAppOf ``un then .unit
  else .atom

abbrev Symbols := Std.HashMap Expr Nat

structure Mono where
  e : Expr
  vec : V
deriving Inhabited

structure Edge where
  src : Mono
  dst : Mono
  ink : Bool
  bit : Bool
  /-- LP form dst - src. Parity also gives the sign equation. -/
  diff : V
deriving Inhabited

def Edge.bits (e : Edge) := Signs.bits e.diff e.bit

inductive Form where
  | top
  | bot
  | live (x : Mono)
  | edge (e : Edge)
  | conj (l r : Form)
  | disj (p q : Expr) (l r : Form)
deriving Inhabited

namespace ReadIR

-- Only cache atoms; tactical use on small arithmetical expressions.

partial def mono (e : Expr) : StateRefT Symbols MetaM Mono := withIncRecDepth do
  checkSystem "rfast"
  match view e with
  | .unit => return ⟨e, []⟩
  | .prod x y => return ⟨e, addV (← mono x).vec (← mono y).vec⟩
  | .power x k => return ⟨e, scale k (← mono x).vec⟩
  | .atom =>
    let i ← modifyGet fun s =>
      if let some i := s[e]? then (i, s)
      else
        let i := s.size + 1
        (i, s.insert e i)
    -- Intended for small inputs; keep sparse merges and normal forms shallow.
    if i > 512 then throwError "rfast: too many symbols"
    return ⟨e, [(i, 1)]⟩

partial def form (t : Expr) : StateRefT Symbols MetaM Form := withIncRecDepth do
  checkSystem "rfast"
  match_expr (meta := false) t with
  | True => return .top
  | False => return .bot
  | Live _ x => return .live (← mono x)
  | Big _ b x y => edge false b x y
  | Ink _ b x y => edge true b x y
  | And x y => return .conj (← form x) (← form y)
  | Or x y => return .disj x y (← form x) (← form y)
  | _ => throwError "rfast internal error: unexpected edge formula {t}"
where
  edge ink (b : Expr) x y : StateRefT Symbols MetaM Form := do
    let a ← mono x
    let d ← mono y
    return Form.edge ⟨a, d, ink, b.isConstOf ``true, addV d.vec (negV a.vec)⟩

def readAll (proofs : Array Expr) : MetaM (Array (Form × Expr) × Symbols) := do
  let go : StateRefT Symbols MetaM _ := proofs.mapM fun p => do return (← form (← inferType p), p)
  go.run {}

end ReadIR

structure Setup where
  sky : Sky
  symbols : Symbols

abbrev M := ReaderT Setup MetaM

/-- Edge after activation. Proof concludes Ahead for magnitude edges,
Tint on the pair for sign edges. -/
structure Active where
  edge : Edge
  proof : Expr
deriving Inhabited

/-! ## Generating conflict certificates

Multiplying active edges along simplex or parity conflict yields:

* `Ahead true x y`, where monomials x and y are equal after normalizing;
* `Tint true x`, where x has only even exponents after normalizing.

Normalize `e^n` to a word (sorted list of powers) by mergesort on
the expression tree: multiply `n` through power nodes, merge words at
product nodes. -/

namespace Cert

structure Letter where
  index : Nat
  symbol : Expr
  count : Nat

inductive Word where
  | empty
  | more (total : Expr) (head : Letter) (tail : Word)
deriving Inhabited

def Word.term : Word → Sky → Expr
  | .empty => fun s => s.app ``un #[]
  | .more e _ _ => fun _ => e

def Letter.term (l : Letter) (s : Sky) :=
  s.app ``pwr #[l.symbol, mkRawNatLit l.count]

def cons (s : Sky) (l : Letter) (w : Word) : Word :=
  .more (s.app ``pair #[l.term s, w.term s]) l w

/-- Return merged word with a Join proof. -/
partial def merge (s : Sky) (x y : Word) : Word × Expr :=
  match x, y with
  | .empty, _ => (y, s.app ``leftUnit #[y.term s])
  | _, .empty => (x, s.app ``rightUnit #[x.term s])
  | .more _ i a, .more _ j b =>
    if i.index < j.index then
      let (c, h) := merge s a y
      (cons s i c, s.app ``moveL #[i.term s, a.term s, y.term s, c.term s, h])
    else if j.index < i.index then
      let (c, h) := merge s x b
      (cons s j c, s.app ``moveR #[j.term s, x.term s, b.term s, c.term s, h])
    else
      let (c, h) := merge s a b
      (cons s {i with count := i.count + j.count} c,
        s.app ``moveBoth #[i.symbol, mkRawNatLit i.count, mkRawNatLit j.count,
          a.term s, b.term s, c.term s, h])

partial def normalize (e : Expr) (n : Nat) : M (Word × Expr) := withIncRecDepth do
  checkSystem "rfast"
  let s := (← read).sky
  if n == 0 then return (.empty, s.app ``redZero #[e])
  let k := mkRawNatLit n
  match view e with
  | .unit => return (.empty, s.app ``redUn #[k])
  | .atom =>
    let i := (← read).symbols[e]!
    return (cons s ⟨i, e, n⟩ .empty, s.app ``redAtom #[e, k])
  | .power x p =>
    let (a, h) ← normalize x (p*n)
    return (a, s.app ``redPow #[x, a.term s, k, mkRawNatLit p, h])
  | .prod x y =>
    let (a, f) ← normalize x n
    let (b, g) ← normalize y n
    let (c, h) := merge s a b
    return (c, s.app ``redMul #[x, y, a.term s, b.term s, c.term s, k, f, g, h])

def bright (s : Sky) : Word → Expr
  | .empty => s.app ``brightUn #[]
  | .more _ i a => s.app ``brightPow #[i.symbol, mkRawNatLit (i.count/2), a.term s, bright s a]

/-- Balanced combination (nonempty input). -/
partial def reduce {α : Type} [Inhabited α] (f : α → α → α) (xs : Array α) : α :=
  go 0 xs.size
where
  go i j :=
    if i+1 >= j then xs[i]!
    else
      let k := (i+j)/2
      f (go i k) (go k j)

def magnitude (active : Array Active) (weights : List (Nat × Nat)) : M Expr := do
  let s := (← read).sky
  -- strict?, lhs, rhs and proof
  let rows := weights.map fun (i, n) =>
    let ⟨e, h⟩ := active[i]!
    let x := e.src.e
    let y := e.dst.e
    if n == 1 then (e.bit, x, y, h) else
      let pow t := s.app ``pwr #[t, mkRawNatLit n]
      (e.bit, pow x, pow y, s.app ``aheadPow #[toExpr e.bit, x, y, mkRawNatLit (n-1), h])
  let (_, x, y, h) := reduce (xs := rows.toArray) fun (i, x, y, f) (j, a, b, g) =>
    (i || j, s.app ``pair #[x, a], s.app ``pair #[y, b],
     s.app ``aheadMul #[toExpr i, toExpr j, x, y, a, b, f, g])
  let (z, f) ← normalize x 1
  let (_, g) ← normalize y 1
  return s.app ``aheadFalse #[x, y, z.term s, h, f, g]

def parity (active : Array Active) (ids : List Nat) : M Expr := do
  let s := (← read).sky
  -- odd?, term and proof
  let rows := ids.map fun i =>
    let ⟨e, h⟩ := active[i]!
    (e.bit, s.app ``pair #[e.src.e, e.dst.e], h)
  let (_, x, h) := reduce (xs := rows.toArray) fun (i, x, f) (j, y, g) =>
    (i ^^ j, s.app ``pair #[x, y],
     s.app ``tintMul #[toExpr i, toExpr j, x, y, f, g])
  let (z, f) ← normalize x 1
  return s.app ``tintFalse #[x, z.term s, h, f, bright s z]

end Cert

/-! ## Branching

Search maintains:

* Least support closed under the currently asserted edges. (Other atoms
  may be treated as zero until forced.)
* Both linear solvers on the active edges.
* A list of unprocessed disjunctions.

Whenever support or the linear systems change, we may have to split.
To focus the search, use the current model (nonbasic zero, in both systems):
split only on unsatisfied disjunctions. In particular, an edge on an
as-yet unsupported monomial counts as satisfied.

Two-way split with dependency backjump: if a branch proof doesn't mention
the branch assumption, return it immediately (regardless of the other
branch). This helps e.g. with irrelevant terms in possibly unrelated hints;
still prefer small and focused problems. -/

abbrev Known := Array (Option Expr)

def live (k : Known) (x : Mono) : Bool := x.vec.all (fun (i, _) => k[i]!.isSome)

/-- Assemble proof of Live, assuming known support. -/
partial def gather (k : Known) (x : Expr) : M Expr := withIncRecDepth do
  checkSystem "rfast"
  let s := (← read).sky
  match view x with
  | .atom => return k[(← read).symbols[x]!]!.get!
  | .unit => return s.app ``liveUn #[]
  | .prod a b => return s.app ``livePair #[a, b, ← gather k a, ← gather k b]
  | .power a n =>
    if n == 0 then return s.app ``liveZero #[a]
    else return s.app ``livePow #[a, mkRawNatLit n, ← gather k a]

/-- Conversely, record new support. Keep the first proof, so as not to
add dependencies on new branches where unnecessary. -/
partial def learn (k : Known) (x h : Expr) : M Known := withIncRecDepth do
  checkSystem "rfast"
  let s := (← read).sky
  match view x with
  | .atom =>
    let i := (← read).symbols[x]!
    return if k[i]!.isSome then k else k.set! i (some h)
  | .unit => return k
  | .prod a b =>
    let k ← learn k a (s.app ``liveFst #[a, b, h])
    learn k b (s.app ``liveSnd #[a, b, h])
  | .power a n =>
    if n == 0 then return k
    else learn k a (s.app ``liveBase #[a, mkRawNatLit (n-1), h])

def Active.target (ac : Active) (s : Sky) : Expr :=
  let x := ac.edge.src.e
  let y := ac.edge.dst.e
  let b := toExpr ac.edge.bit
  if ac.edge.ink then
    s.app ``liveSnd #[x, y, s.app ``tintLive #[s.app ``pair #[x, y], b, ac.proof]]
  else s.app ``Ahead.target #[b, x, y, ac.proof]

structure State where
  known : Known
  todo : Array (Edge × Expr)
  active : Array Active
  pending : List (Form × Expr)
  lp : LP.Board
  signs : Signs.Rows
deriving Inhabited

def start (size : Nat) : State :=
  ⟨Array.replicate size none, #[], #[], [], LP.start size, Signs.start size⟩

/-- Enqueue one assertion; or already a literal contradiction. -/
partial def assumeForm (st : State) (f : Form) (h : Expr) :
    M (Except Expr State) := withIncRecDepth do
  checkSystem "rfast"
  match f with
  | .top => return .ok st
  | .bot => return .error h
  | .live x => return .ok {st with known := ← learn st.known x.e h}
  | .edge e => return .ok {st with todo := st.todo.push (e, h)}
  | .disj .. => return .ok {st with pending := (f, h) :: st.pending}
  | .conj a b =>
    match ← assumeForm st a (.proj ``And 0 h) with
    | .error e => return .error e
    | .ok st => assumeForm st b (.proj ``And 1 h)

/-- Propagate support and feed both solvers. -/
def close (st : State) : M (Except Expr State) := do
  let mut known := st.known
  let mut todo := st.todo
  let mut active := st.active
  let mut lp := st.lp
  let mut signs := st.signs
  let mut lpChanged := false
  repeat
    let mut changed := false
    let mut next := #[]
    for (e, h) in todo do
      if live known e.src then
        let ac : Active := ⟨e, mkApp h (← gather known e.src.e)⟩
        let n := active.size
        active := active.push ac
        if e.ink then
          lp := LP.skip lp
          match Signs.insert signs e.bits (1 <<< n) with
          | .ok r => signs := r
          | .error ids => return .error (← Cert.parity active ids)
        else
          lp := LP.push lp e.diff e.bit
          lpChanged := true
        if !live known e.dst then
          known ← learn known e.dst.e (ac.target (← read).sky)
          changed := true
      else next := next.push (e, h)
    todo := next
    if !changed then break
  if lpChanged then
    match ← LP.solve lp with
    | .ok r => lp := r
    | .error weights => return .error (← Cert.magnitude active weights)
  return .ok {st with known, todo, active, lp, signs}

def satisfied (st : State) : Form → Bool
  | .top => true
  | .bot => false
  | .live x => live st.known x
  | .edge e =>
    !live st.known e.src ||
    (live st.known e.dst &&
      if e.ink then Signs.satisfied st.signs e.bits
      else LP.satisfied st.lp e.diff e.bit)
  | .conj a b => satisfied st a && satisfied st b
  | .disj _ _ a b => satisfied st a || satisfied st b

def choose (st : State) : Option ((Form × Expr) × State) :=
  go [] st.pending
where
  go prev
    | [] => none
    | r :: rs =>
      if satisfied st r.1 then go (r::prev) rs
      else some (r, {st with pending := prev.reverse ++ rs})

def report (st : State) : M Expr := do
  let symbols := (← read).symbols
  let lines := ((symbols.toList.mergeSort fun a b => a.2 <= b.2).take 32).map fun (x, i) =>
    if st.known[i]!.isNone then m!"\n  {x} : zero"
    else
      let sign := if Signs.satisfied st.signs (1 <<< i) then "+" else "-"
      m!"\n  {x} : {sign}, mag {toString (LP.value st.lp i)}"
  let more := if symbols.size > 32 then "\n  ..." else ""
  throwError "rfast failed. Candidate in signed tropical abstraction (needn't lift; \
    mags are log-magnitudes):{MessageData.joinSep lines ""}{more}"

partial def search (st : State) : M Expr := withIncRecDepth do
  checkSystem "rfast"
  match ← close st with
  | .error h => return h
  | .ok st =>
    let some ((.disj p q a b, h), st) := choose st
      | report st
    -- Fresh virtual hypotheses, discharged below.
    match ← branch st a p with
    | .error r => return r
    | .ok u =>
      match ← branch st b q with
      | .error r => return r
      | .ok v => return call ``split #[p, q, h, u, v]
where
  branch st f ty : M (Except Expr Expr) := do
    let i ← mkFreshFVarId
    let x := mkFVar i
    let r ← match ← assumeForm st f x with
      | .error e => pure e
      | .ok st => search st
    let body := r.abstract #[x]
    if !body.hasLooseBVars then return .error r
    return .ok (mkLambda `h .default ty body)

def refute (facts : Array (Form × Expr)) : M Expr := do
  let mut st := start ((← read).symbols.size + 1)
  for (f, h) in facts do
    match ← assumeForm st f h with
    | .error e => return e
    | .ok s => st := s
  search {st with pending := st.pending.reverse}

/-- Try to construct a proof of proposition `p`, given proof terms `hs`.
See module `RFast` for syntax expectations and limitations. -/
public def prove (p : Expr) (hs : Array Expr) : MetaM Expr :=
  withNewMCtxDepth <| withConfig (fun c => { c with offsetCnstrs := false }) do
    let p ← instantiateMVars p
    unless ← isProp p do throwError "rfast: expected proposition"
    let s : Sky := ⟨← synthInstance (mkConst ``Overcast)⟩
    withLocalDeclD `neg (mkNot p) fun neg => do
      let proofs ← Parser.parse s (#[neg] ++ (← hs.mapM instantiateMVars))
      let (facts, symbols) ← ReadIR.readAll proofs
      let h ← refute facts ⟨s, symbols⟩
      return call ``Classical.byContradiction #[p, ← mkLambdaFVars #[neg] h]

open Lean.Elab.Tactic

public section

/-- Fast solver for signed tropical arithmetic in clouds; see module `RFast`. -/
scoped elab &"rfast" "[" hs:term,* "]" : tactic =>
  closeMainGoalUsing `rfast fun p _ => do
    prove p (← hs.getElems.mapM fun h => elabTerm h none)

end
end -- meta

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Cloud.RFast
