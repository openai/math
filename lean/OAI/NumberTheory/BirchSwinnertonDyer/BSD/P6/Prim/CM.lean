module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Curve
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Isogeny

/-!
# Complex multiplication
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

open CategoryTheory

/-- Having a noninteger endomorphism over an algebraic closure. -/
def CM (E : EC ℚ) : Prop :=
  ¬∀ f : End (E.toGS.bc (algebraMap ℚ Qa)), ∃ m : ℤ, f = m • 1

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
