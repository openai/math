module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Family
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Family.Stave
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.WDivisor

/-!
# The Grooved input for edge symbols
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden

variable (D t : ℕ) [Tall D]

private theorem exists_grooved : Nonempty ((family D t).Grooved) := by
  exact grooved_theorem D t

/-- Divisors for the torsion incidence conditions and divisor ratio
description of the W functions. -/
public noncomputable def grooved : (family D t).Grooved :=
  (exists_grooved D t).some

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden
