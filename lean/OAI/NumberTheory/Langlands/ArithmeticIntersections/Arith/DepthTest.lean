module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Isogeny

/-!
# Depth test

A lower bound predicate on *generic* bundle maps. One may restrict to rational maps
in this predicate. Distinct laws include:

* composition and integrality (Basic); this pulls along any AddMap
* tensor
* spectator: adding a spectator preserves and detects bounds on isogenies

We will also use the spectator law on tests obtained from compact place tests along
a jet. We don't need a tensor-additivity law on these pullbacks.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac


structure DepthTest (R : Arith) where
  holds (A B : R.Bundle) (f : Mor A.gen B.gen) (r : ℝ) : Prop

namespace DepthTest

variable {R : Arith} (d : R.DepthTest)

/-- Lower depth bound. -/
def Lower (u : R.Isogeny) (r : ℝ) : Prop :=
  d.holds u.src u.tgt u.hom r

/-- Upper bound = pole bound for the inverse. -/
def Upper (u : R.Isogeny) (r : ℝ) : Prop :=
  d.holds u.tgt u.src u.inv (-r)

structure Basic : Prop where
  mono : ∀ {A B f r s}, d.holds A B f r → s ≤ r → d.holds A B f s
  integral : ∀ {A B f}, Bundle.Integral A B f → d.holds A B f 0
  seq : ∀ {A B C f g r s},
    d.holds A B f r → d.holds B C g s → d.holds A C (f ≫ₐ g) (r+s)

structure Tensor : Prop where
  tensor : ∀ {A B C D f g r s},
    d.holds A B f r → d.holds C D g s →
    d.holds (A.tensor C) (B.tensor D) (f ⊗ₐ g) (r+s)

end DepthTest
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
