module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.FPrice.ExteriorBaseFPriceCore

/-!
# Inferring exponents in price estimates

`fprice` synthesizes a price bound for an expression by recursion using
rules, and proves a goal by comparing exponents (using `price`).
`fslide` does symbolic replacement with error bounds.
See examples at end.

Especially for when estimates proceed in a forward direction through
operations (possibly user-defined, possibly under binders) with less
need for reasoning backwards from constraints. See also
`...Base.ZPrice`, `...Exterior.DPrice`, etc., for different solvers.

### Usage

* Goal: `Price` (`High` to need a strict margin), `Low`, `ExactPrice` to
  prove both bounds.
* `fprice [h1,h2] with [a1,a2]` where the `h`-proofs are **rules** used
  in the forward pass; the `a`-proofs are hints for the arithmetic.
  Both brackets optional, individually. No assumption search.
* `fprice +goals [h1,h2]` to see the arithmetic goals.
* `fprice +diff` to **prefer difference estimates** for `x - y` where
  `x` and `y` share structure. When multiplying factors, may also
  require price bounds on factors from `y`. See `[fprice_diff]`
  rules below.
* `fslide [d1,d2] [hints]` on a `Price` goal: use given difference
  estimates to make symbolic changes. Such a `d` should be a price rule for a
  difference written as `x - y` (fixed head/arity in `x`; infer `y` from `x`).
  Make a top-down pass changing occurrences of `x` to `y` under
  nondependent explicit arguments. Estimate the difference to the
  new expression as by `fprice +diff`. Also accepts flags after the first
  bracket and `with` as for `fprice`. Can e.g. result in a goal of showing
  `Price` of an expression equal to zero.

### Rules

A rule is a proof of a `Price`, `High` (weakened to `Price`), `Low` or
`ExactPrice` bound, possibly under binders (use explicit `∀`). Each
rule is tried to build a price estimate at an occurrence of the
same head symbol and number of arguments as in the rule conclusion.
The arguments should be inferable by matching, instance synthesis,
or by setting price parameters via hypotheses:

* When a rule applies we recursively prove all of its pricing premises
  (also allowing binders). Thus exponent variables occurring directly
  in these (e.g. `p` in `Price p x`) are instantiated upon first such
  use. So if e.g. adding, allow two exponent variables in the premises
  and give a conclusion with the min.
* If a premise (e.g. `Price 0 x`) requires an estimate of given
  strength, we just prove the inequality as at the final step.
* Use standard instances, ordinary notation throughout; no dependence
  on proofs. Can also have side conditions (left as goals).

Rules can be registered with `[fprice]`. With `[fprice_diff]`,
must have conclusion on `x-y`; only tried with `+diff`, and when
matching a stricter prefilter (syntactic operand equality).
Optional priorities (normal=1000). Within the project, prefer local
or scoped rules; of course a global/scoped rule must be public.

### Limitations

* **Deterministic**, no backtracking after matching rule. For given
  head & arity, explicitly supplied rules (in order) are tried first,
  then registered rules (by priority). Then try rule on fewer arguments
  (project array bound). As a fallback, price a lambda directly or
  unfold a reducible head. Matching is heuristic. Especially for
  subtraction, use consistent syntax or a rule can be missed.
* For arrays/sums, the synthesized exponent at an element/term must
  not depend on its index.
* No top exponent; `0` gets a fixed exponent like `1000`.
* As with `price`, arithmetic has parsing and solver limitations
  (slots, linearity, heuristic, etc.). Large problems, e.g. many
  differences or branching in the arithmetic solver, can be expensive.
  Use on small goals; avoid expensive defeq, large closed arithmetic,
  etc. Also `fslide` can traverse much of the expression; use on simple
  expressions, avoid binders with dependencies or large expanded size.
* API: `FPrice.solve` and `FPrice.parseArgs` (can use different
  Auction options).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.FPrice

set_option autoImplicit false

public section

open Ultra
open scoped ComplexConjugate Matrix

attribute [fprice]
  ExactPrice.I ExactPrice.logSize ExactPrice.mon
  ExactPrice.phase ExactPrice.wave ExactPrice.pi_const
  Low.abs Low.add Low.conj Low.csqrt Low.div Low.inv Low.mul Low.neg Low.norm Low.normSq
  Low.ofK Low.pow Low.smul Low.sqrt Low.sub
  Price.abs Price.complex Price.conj Price.cos Price.csqrt Price.div
  Price.flatGlue Price.fst Price.im Price.intCast Price.inv Price.log
  Price.mul Price.mulVec Price.natCast Price.neg Price.norm Price.normSq
  Price.ofK Price.one Price.pow Price.re Price.real
  Price.rlog Price.sin Price.smoothTransition Price.smul Price.snd Price.sqrt Price.sum

attribute [fprice 1001] Price.matMul
attribute [fprice 950] ExactPrice.one
attribute [fprice 500] Price.ofNat

variable {p q : ℝ} {A B : Type} [Prices A] [Prices B]

@[fprice] theorem add [AddCommGroup A] [PriceGroup A] {x y : A}
    (h : Price p x) (g : Price q y) : Price (min p q) (x+y) :=
  (h.mono (min_le_left ..)).add (g.mono (min_le_right ..))

@[fprice] theorem sub [AddCommGroup A] [PriceGroup A] {x y : A}
    (h : Price p x) (g : Price q y) : Price (min p q) (x-y) :=
  (h.mono (min_le_left ..)).sub (g.mono (min_le_right ..))

@[fprice] theorem pair {x : A} {y : B}
    (h : Price p x) (g : Price q y) : Price (min p q) (x,y) :=
  (h.mono (min_le_left ..)).pair (g.mono (min_le_right ..))

/-- Finite stand-in; for another desired bound on zero, supply it as a hint. -/
@[fprice] theorem zero [AddCommGroup A] [PriceGroup A] : Price 1000 (0 : A) := .zero

@[fprice] theorem ite {x y : A} (c : Prop) [Decidable c]
    (h : c → Price p x) (g : ¬ c → Price q y) :
    Price (min p q) (if c then x else y) := by
  split
  · exact (h ‹_›).mono (min_le_left ..)
  · exact (g ‹_›).mono (min_le_right ..)

variable {ι κ : Type}

@[fprice] theorem dot [NonUnitalNonAssocRing A] [PriceGroup A] [PriceMul A]
    [Fintype ι] {x y : ι → A} (h : Price p x) (g : Price q y) :
    Price (p+q) (x ⬝ᵥ y) :=
  Price.sum fun i _ => (h.apply i).mul (g.apply i)

@[fprice] theorem of {x : ι → κ → A}
    (h : Price p x) : Price p (Matrix.of x) := h

@[fprice] theorem transpose {x : Matrix ι κ A}
    (h : Price p x) : Price p xᵀ := fun _ _ => h.entry _ _

section
variable [Zoom]

@[fprice] theorem mk {x y : K}
    (h : Price p x) (g : Price q y) : Price (min p q) (KC.mk x y) :=
  (h.mono (min_le_left ..)).mk (g.mono (min_le_right ..))

@[fprice] theorem priceStar {x : KC} (h : Price p x) : Price p (star x) := h.conj
@[fprice] theorem lowStar {x : KC} (h : Low p x) : Low p (star x) := h.conj

@[fprice] theorem lowReal {x : ℝ} (h : x ≠ 0) : Low 0 (K.real x) :=
  (ExactPrice.real h).low

@[fprice] theorem lowComplex {x : ℂ} (h : x ≠ 0) : Low 0 (KC.complex x) :=
  (ExactPrice.complex h).low

@[fprice 500] theorem lowOfNat (n : ℕ) [n.AtLeastTwo] : Low 0 (OfNat.ofNat n : K) := by
  simpa only [map_ofNat] using lowReal (x := OfNat.ofNat n) (NeZero.ne _)

@[fprice 500] theorem lowOfNatC (n : ℕ) [n.AtLeastTwo] : Low 0 (OfNat.ofNat n : KC) := by
  simpa only [map_ofNat] using lowComplex (x := OfNat.ofNat n) (NeZero.ne _)

end

/-! ## Rules for matching pairs -/

variable {r s : ℝ}

@[fprice_diff 3000] theorem self [AddCommGroup A] [PriceGroup A] (x : A) :
    Price 1000 (x-x) := by rw [sub_self]; exact .zero

section
variable [AddCommGroup A] {x x' y y' : A}

@[fprice_diff 2000] theorem add_left (h : Price p (x-x')) :
    Price p ((x+y) - (x'+y)) := by rwa [add_sub_add_right_eq_sub]

@[fprice_diff 2000] theorem add_right (h : Price p (y-y')) :
    Price p ((x+y) - (x+y')) := by rwa [add_sub_add_left_eq_sub]

@[fprice_diff 2000] theorem sub_left (h : Price p (x-x')) :
    Price p ((x-y) - (x'-y)) := by rwa [sub_sub_sub_cancel_right]

variable [PriceGroup A]

@[fprice_diff 2000] theorem sub_right (h : Price p (y-y')) :
    Price p ((x-y) - (x-y')) := by rw [sub_sub_sub_cancel_left]; exact h.sub_symm

@[fprice_diff 1500] theorem neg_both (h : Price p (x-x')) :
    Price p (-x - -x') := by rw [neg_sub_neg]; exact h.sub_symm

@[fprice_diff 1500] theorem add_both (h : Price p (x-x')) (g : Price q (y-y')) :
    Price (min p q) ((x+y) - (x'+y')) := by
  rw [add_sub_add_comm]
  exact add h g

@[fprice_diff 1500] theorem sub_both (h : Price p (x-x')) (g : Price q (y-y')) :
    Price (min p q) ((x-y) - (x'-y')) := by
  rw [sub_sub_sub_comm]
  exact sub h g

@[fprice_diff 1500] theorem sum_both {t : Finset ι} {f g : ι → A}
    (h : ∀ i ∈ t, Price p (f i - g i)) :
    Price p (∑ i ∈ t, f i - ∑ i ∈ t, g i) := by
  rw [← Finset.sum_sub_distrib]
  exact .sum h

end

section
variable [NonUnitalNonAssocRing A] [PriceMul A] {x x' y y' : A}

@[fprice_diff 2000] theorem mul_left (h : Price p (x-x')) (g : Price q y) :
    Price (p+q) (x*y-x'*y) := by rw [← sub_mul]; exact h.mul g

@[fprice_diff 2000] theorem mul_right (h : Price p x) (g : Price q (y-y')) :
    Price (p+q) (x*y-x*y') := by rw [← mul_sub]; exact h.mul g

@[fprice_diff 1500] theorem mul_both [PriceGroup A]
    (h : Price p (x-x')) (g : Price q (y-y')) (u : Price r x') (v : Price s y') :
    Price (min (p + min q s) (r+q)) (x*y-x'*y') := by
  have v' : Price (min q s) y := sub_add_cancel y y' ▸ add g v
  rw [← sub_add_sub_cancel (x*y) (x'*y)]
  exact add (mul_left h v') (mul_right u g)
end

section
variable [Ring A] [AddCommGroup B] [Module A B] [PriceSMul A B]
  {x x' : A} {y y' : B}

@[fprice_diff 2000] theorem smul_left (h : Price p (x-x')) (g : Price q y) :
    Price (p+q) (x • y - x' • y) := by rw [← sub_smul]; exact h.smul g

@[fprice_diff 2000] theorem smul_right (h : Price p x) (g : Price q (y-y')) :
    Price (p+q) (x • y - x • y') := by rw [← smul_sub]; exact h.smul g

@[fprice_diff 1500] theorem smul_both [PriceGroup B]
    (h : Price p (x-x')) (g : Price q (y-y')) (u : Price r x') (v : Price s y') :
    Price (min (p + min q s) (r+q)) (x • y - x' • y') := by
  have v' : Price (min q s) y := sub_add_cancel y y' ▸ add g v
  rw [← sub_add_sub_cancel (x • y) (x' • y)]
  exact add (smul_left h v') (smul_right u g)
end

section
variable [Field A] [PriceMul A] [PriceInv A] {x x' y y' : A}

@[fprice_diff 2000] theorem div_left (h : Price p (x-x')) (g : Low q y) :
    Price (p-q) (x/y - x'/y) := by rw [← sub_div]; exact h.div g

variable [PriceGroup A] {t : ℝ}

@[fprice_diff 1500] theorem inv_both (h : Price p (x-x')) (g : Low q x) (u : Low r x') :
    Price (p - (q+r)) (x⁻¹ - x'⁻¹) := by
  rw [inv_sub_inv g.ne_zero u.ne_zero]
  exact h.sub_symm.div (g.mul u)

@[fprice_diff 1500] theorem div_both (h : Price p (x-x')) (g : Price q (y-y'))
    (u : Price r x') (v : Low s y) (w : Low t y') :
    Price (min (p-s) (r + (q - (s+t)))) (x/y - x'/y') := by
  rw [← sub_add_sub_cancel (x/y) (x'/y)]
  apply add (div_left h v)
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_right u (inv_both g v w)

end

@[fprice_diff 1500] theorem sq_both [Ring A] [PriceGroup A] [PriceMul A] {x x' : A}
    (h : Price p (x-x')) (g : Price q x') :
    Price (p + min p q) (x^2 - x'^2) := by
  rw [sq, sq]
  exact (mul_both h h g g).mono (le_min le_rfl <|
    (add_le_add le_rfl (min_le_right ..)).trans_eq (add_comm p q))

section
variable [Zoom] {x y : K} {z w : KC}

attribute [fprice_diff 1500] Price.sin_sub Price.cos_sub Price.phase_sub Price.wave_sub

@[fprice_diff 1500] theorem ofK_both (h : Price p (x-y)) : Price p ((x:KC) - y) := by
  rw [← KC.ofK_sub]
  exact h.ofK

@[fprice_diff 1500] theorem conj_both (h : Price p (z-w)) : Price p (conj z - conj w) := by
  rw [← map_sub]
  exact h.conj

@[fprice_diff 1500] theorem re_both (h : Price p (z-w)) : Price p (z.re - w.re) := by
  rw [← KC.sub_re]; exact h.re

@[fprice_diff 1500] theorem im_both (h : Price p (z-w)) : Price p (z.im - w.im) := by
  rw [← KC.sub_im]; exact h.im

@[fprice_diff 1500] theorem star_both (h : Price p (z-w)) : Price p (star z - star w) :=
  conj_both h

end

/-! ## Examples -/

variable [Zoom]

example {X Y : Matrix (Fin 2) (Fin 2) K} (hx : Price p X) (hy : Price q Y)
    (hp : 1 ≤ p+q) (i j : Fin 2) :
    Price 1 ((X*Y) i j) := by
  fprice [hx, hy] with [hp]

example (f : K → K) (hf : ∀ {a : ℝ} {x}, Price a x → Price (2*a) (f x)) :
    Price 0 (∑ _i : Fin 3, f 1) := by
  fprice [hf]

example (z w : KC) (h : Price 2 (z-w)) :
    Price 1 ((z.re / 2 + (mon 1)) - w.re / 2) := by
  fslide [h]
  rw [add_sub_cancel_left]
  fprice

example (x y z : KC) (h : Price p (x-y)) (g : Low p z) :
    Price 0 ((x / z)^1 - y / z) := by
  rw [pow_one]
  fprice +diff [h,g]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.FPrice
