module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DRModel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DRModelImpl

/-! # Existence of B_dR -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

theorem DRModel.nonempty (p : Nat.Primes) : Nonempty (DRModel p) := by
  exact DRModel.nonempty_impl p

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
