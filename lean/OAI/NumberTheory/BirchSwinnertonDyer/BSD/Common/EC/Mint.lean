module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Ledger

/-!

# A strong horizontal primitivity input

For relative comparison of two elliptic curves, **one** curve satisfying `Mint`
will be especially useful. This is an input at almost all primes simultaneously.

In contrast, the *one-sided* input (`current_eventually`) suffices
for some other calculations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch Brand
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

open Filter

def Stamped (E : EC ℚ) (p : Primes) : Prop :=
  ∀ τ : Branch p, ∃ S y D b z h, E.Ledger S τ y D b z h ∧ Associated (algebraMap _ (Λ p) b) h

/-- Eventual horizontal primitivity: a ledger of determinant coordinate
a unit (that is, numerator associated to the nonzero denominator),
for every branch at every sufficiently large prime. -/
def Mint (E : EC ℚ) : Prop :=
  ∀ᶠ p in cofinite, E.Stamped p

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
