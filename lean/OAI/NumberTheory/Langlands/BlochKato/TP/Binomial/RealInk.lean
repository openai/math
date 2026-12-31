module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Binomial.Letter

/-!
# Real-amount marker actors
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Binomial
open MPoly MvPolynomial

/-- A marker multiplier system. Here U denotes costs (in global
application normalized as for fixed actors), not necessarily box costs.
`ok` can include predicates such as being static and fixed.
-/
structure RealInk (R U : Type*) where
  ok : R → U → Prop
  /-- Cost vector with arithmetic height and marker widths. -/
  up : ℝ → (ℕ →₀ ℝ) → U
  /-- Exact charge for a scalar. -/
  principal : K → U
  /-- Marker unit translation charge. -/
  shift : ℕ → U
  write : Film → ℝ → R

namespace RealInk

variable {R U : Type*}
variable (p : RealInk R U)

def bill (f : Film) : U :=
  p.up (rate f) (widthVec f)

def tail (f g : Film) (d : ℕ) : U :=
  p.up (max (rate f) (rate g) + 1)
    ((gap d : ℝ) • (widthVec f ⊔ widthVec g))

variable [CommSemiring R] [AddCommGroup U]

/-- Exact movement: unit with charged inverse. -/
def Pin (x : R) (u : U) : Prop :=
  p.ok x u ∧ ∃ y, x * y = 1 ∧ p.ok y (-u)

/-- Equal up to an invertible multiplier charged zero in both directions. -/
def Twin (x y : R) : Prop :=
  ∃ a, p.Pin a 0 ∧ x = y * a

variable [SMul ℝ U]

structure Realized : Prop where
  write_at_zero : ∀ f : Film, Integral f → p.write f 0 = 1
  write_zero : ∀ r : ℝ, 0 < r → p.write 0 r = 0
  write_one : ∀ r : ℝ, 0 ≤ r → p.Twin (p.write 1 r) 1
  write_mul : ∀ f g : Film, Integral f → Integral g → ∀ r : ℝ, 0 ≤ r →
    p.Twin (p.write (f*g) r) (p.write f r * p.write g r)
  write_both : ∀ f : Film, Integral f → ∀ r s : ℝ, 0 ≤ r → 0 ≤ s →
    p.Twin (p.write f (r+s)) (p.write f r * p.write f s)
  limit : ∀ f : Film, Integral f → ∀ r : ℝ, 0 ≤ r →
    p.ok (p.write f r) (r • p.bill f)
  split : ∀ f g : Film, Integral f → Integral g → ∀ r : ℝ, 0 < r →
    ∀ d : ℕ, 1 ≤ d →
    ∃ xs : Fin (d+1) → R, (∀ i, p.ok (xs i) (r • p.tail f g d)) ∧
      p.write (f+g) r = ∑ i, p.write f (r * front i) * p.write g (r * back i) * xs i
  scalar : ∀ a : K, IsIntegral ℤ a → a ≠ 0 → ∀ r : ℝ, 0 ≤ r →
    p.Pin (p.write (C a) r) (r • p.principal a)
  marker : ∀ i : ℕ, ∀ r : ℝ, 0 ≤ r →
    p.Pin (p.write (X i) r) (r • p.shift i)

end RealInk
end OAI.NumberTheory.Langlands.BlochKato.TP.Binomial
