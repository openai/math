module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.Field.Rat

/-!
# Four ordered bars

For Tag removal we need an error-accounting device for dyadic expansions.
It lets us combine the easy estimates for two-step templates (positive
shifts, then negative shifts) even when the arrangement of a second family
of templates depends on labels in the first family. We work on individual
tensor entries. Characteristic-independent features like topology are
tracked elsewhere.

Consider exact expansions with four ordered scales (++ notation below means
two consecutive positive steps, which we don't use; here we always use
`+ - + -`). Leaves have a *weight* giving all four nonnegative shift
magnitudes. Untruncated shifts are the signed partial sums of these weights.

At each border between two steps, truncate if the running shift leaves a given
window (allow also truncation at the last border). We don't actually
store the intermediate coefficients: the validity condition is that for
every prefix of weights, the sum of the descendants scaled by their
*suffix-only* shifts either

* is an integer (after a positive step), or
* is small, with the bound in ℓ¹ (after a negative step).

We write these conditions using tests depending only on the prefix.
A final ℓ¹ estimate is on leaves (stronger than an estimate grouping the
leaves of each weight). Thus we can bound post-truncation heights.

No relation between leaf counts and shift scales is needed for this calculus.
In applications, it is useful to budget ℓ¹ syntactically, e.g., when
contracting a width-`w` wire, charging a factor `2^w`.

`Two` is an abbreviation for the special case with only the first two steps.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Obar

abbrev Pair := ℕ × ℕ

/-- The prefix pair (positive step, negative step) and suffix pair. -/
abbrev Weight := Pair × Pair

def signed (x : Pair) : ℤ := x.1 - (x.2 : ℤ)

def shift (x : Weight) : ℤ := signed x.1 + signed x.2

def mass (x : Weight) : ℕ := x.1.1 + x.1.2 + (x.2.1 + x.2.2)

def integral (x : ℚ) : Prop := ∃ z : ℤ, x = z

/-- Validity of an exact dyadic expansion. The two nonfinal tests after
positive steps are for integrality. The nonfinal test after a negative step
is in dual form (against bounded multipliers).

The leaves may be a multiset: `ι` (finite in applications) simply indexes
the weight/value pairs, with no injectivity intended. -/
structure Four {ι : Type} (h : ℕ) (w : ι → Weight) (x : ℤ) (s : ι → ℤ) : Prop where
  identity : (x : ℚ) = ∑ᶠ i, 2 ^ shift (w i) * (s i : ℚ)
  pos₁ (f : ℕ → ℤ) :
    integral (∑ᶠ i, 2 ^ (-(↑((w i).1.2) : ℤ) + signed (w i).2) *
              (s i : ℚ) * (f (w i).1.1 : ℚ))
  neg (f : Pair → ℚ) (b : ℚ) (bound : ∀ z, |f z| ≤ b) :
    |∑ᶠ i, 2 ^ signed (w i).2 * (s i : ℚ) * f (w i).1| ≤ 2 ^ h * b
  pos₂ (f : Pair × ℕ → ℤ) :
    integral (∑ᶠ i, 2 ^ (-(↑((w i).2.2) : ℤ)) *
              (s i : ℚ) * (f ((w i).1, (w i).2.1) : ℚ))
  l1 : (∑ᶠ i, |(s i : ℚ)|) ≤ 2 ^ h

abbrev Two {ι : Type} (h : ℕ) (w : ι → Pair) (x : ℤ) (s : ι → ℤ) : Prop :=
  Four h (fun i => (w i, 0)) x s

end OAI.Geometry.Langlands.EF.Obar
