module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.TiltModel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.TiltImpl.TiltImpl

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

theorem tilt_exists (p : Nat.Primes) : Nonempty (TiltModel p) := by
  exact TiltImpl.model p

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
