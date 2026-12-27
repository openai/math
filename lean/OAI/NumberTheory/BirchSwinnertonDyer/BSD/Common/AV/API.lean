module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BlochAction.Core
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BlochAction.Impl


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV

open CategoryTheory BSD.P4.BlochAction
open scoped TensorProduct

variable (A : AV ℚ) [A.BlochSetup]

private theorem hasCore : Nonempty (Core A) := by
  exact exists_core A

noncomputable opaque Gcore : Core A :=
  Classical.choice (hasCore A)

/-- The endomorphism action lifted to the Bloch extension. -/
@[expose] def Gact :
    ℂ ⊗[ℤ] End A.toGS →ₐ[ℂ] ℂ ⊗[ℤ] End A.G :=
  A.Gcore.act

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
