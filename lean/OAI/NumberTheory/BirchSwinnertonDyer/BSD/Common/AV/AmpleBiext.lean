module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Polarization
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProjectiveSaw

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory

/-- An abelian variety admits a biextension (in fact, symmetric)
with ample restriction to the diagonal.

Uses projectivity and the theorem of the cube, not duality. -/
theorem AV.exists_biext_ample {K : Type} [Field K] (A : AV K) :
    ∃ P : Biext A.toGS A.toGS, (P.diagonal (𝟙 _)).IsAmpleClosed := by
  exact AV.exists_biext_ample_saw A.seeSaw

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
