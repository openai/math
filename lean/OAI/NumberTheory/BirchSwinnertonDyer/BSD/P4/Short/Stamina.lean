module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Scale
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.StaminaImpl.StaminaImpl

/-!
# Sensor input for short-edge length estimates
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short
open P2

variable {R : Realization} [R.World] {p : Nat.Primes}
    {I : Type} [Finite I] [LinearOrder I]

theorem stamina (S : Sense R p I) : ∃ r : Rates, Scale S r := by
  exact StaminaImpl.stamina S

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short
