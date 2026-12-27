module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Arithmetic

/-!
# Annihilation of geometric component groups

For an abelian variety over a number field, we use completion at a
finite place and the Néron model as in the arithmetic specification.
Here we are interested in the *geometric* component group of the special
fibre, i.e. the quotient of geometric points by those in the neutral
component (rather than just the subgroup fixed by Frobenius).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian
namespace Points

variable {K : Type} [Field K] [NumberField K] (A : Points K)

/-- Multiplication by m kills the geometric component group at v. -/
def KillsComponentAt (v : FinitePrime K) (m : ℤ) : Prop :=
  ∀ (L : FiniteLocal v) (N : Neron (integers L.F) (A.over L.F))
    (t : N.special.Model) (x : N.special.geom), t.Neutral (m • x)

def KillsComponents (m : ℤ) : Prop := ∀ v, A.KillsComponentAt v m

/-- For a prime p: none of the geometric component group sizes
is divisible by p. Expressed via a simultaneous annihilator
(almost all groups are trivial and the rest finite). -/
def ComponentUnit (p : ℕ) : Prop :=
  ∃ m : ℤ, ¬ (p : ℤ) ∣ m ∧ A.KillsComponents m

end Points
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian
