module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Parity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.ZeroDegree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.PeerActual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Chosen

/-!
Unit test at power weights (p-adic closure statement on values).
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch Brand
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

theorem parity (E : EC ℚ) : ∀ p, Parity E p := by
  exact (Interpolation.calibratedParity P4.Basin.chosen E E.peer).2

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
