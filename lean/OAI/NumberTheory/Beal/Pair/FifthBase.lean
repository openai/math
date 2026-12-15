module
public import Mathlib.RingTheory.Int.Basic

@[expose] public section
set_option autoImplicit false
namespace OAI.NumberTheory.Beal.Pair.Fifth

def phi {R : Type*} [CommRing R] (r : R) : R :=
  1 + r + r^2 + r^3 + r^4

/-- The conditions to test locally. The last field abstracts away the
number field itself; it can be tested in any ring with an appropriate root.
The parameter `d = 0` or `1` records divisibility of `x+y` by 5, the
parameter `u = 0,1,2` records the unit twist. -/
structure Conditions (x y b : ℤ) (d u : ℕ) : Prop where
  primitive : IsCoprime x y
  sum : x + y = 25^d * b^3
  twist : ∀ {R : Type} [CommRing R] (r : R), phi r = 0 →
    ∃ a : R, x + r*y = (r-1)^d * (1+r)^u * a^3

end OAI.NumberTheory.Beal.Pair.Fifth
