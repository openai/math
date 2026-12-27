module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Output
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Tune

/-!
# Slope existence
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

theorem existsSlope (p : Nat.Primes) : Nonempty (Slope p) := by
  exact makeSlope p

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
