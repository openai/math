module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.JetModel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.JetModelImpl

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

theorem JetModel.nonempty (p : Nat.Primes) (n : ℕ) : Nonempty (JetModel p n) := by
  exact JetModel.nonempty_impl p n

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
