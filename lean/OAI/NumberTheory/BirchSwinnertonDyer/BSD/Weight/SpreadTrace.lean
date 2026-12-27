module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.SpreadTest
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Spread.Prove

/-!
A Frobenius trace formula, valid eventually.

For a smooth quasiprojective model of relative dimension d over a
finitely generated subring of the algebraic numbers. Frobenius here
is **arithmetic**. We vary prime and power; at the algebraic numbers
we require powers of Frobenius to approach the identity (thus e.g.
fix the subring). The point count is over the corresponding finite field
and the trace is alternating, ordinary cohomology.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter BSD.Plate

namespace BSD.Weight

variable {A : Type} [CommRing A]

theorem trace (ℓ : ℕ) [Fact ℓ.Prime] [Algebra.FiniteType ℤ A]
    (i : A →+* K) (hi : Function.Injective i) (X : QP A) {d : ℕ} (h : X.Dim d) :
    ∀ᶠ f in Fr.filter, ∃ ha : f.Ready i,
      (f.q : ℚ_[ℓ]) ^ d * χlocal ℓ (X.bc i) f.g = Nat.card (X.space.pt ha.spec) := by
  exact Spread.trace_impl ℓ i hi X h

end BSD.Weight

end OAI.NumberTheory.BirchSwinnertonDyer
