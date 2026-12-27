module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DualDual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DualExistsImpl

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

/-- Existence of dual and Poincaré bundle. -/
theorem AV.exists_dual {K : Type} [Field K] (A : AV K) :
    ∃ (B : AV K) (P : Biext A.toGS B.toGS), P.IsDuality := by
  exact AV.exists_dual_impl A

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
