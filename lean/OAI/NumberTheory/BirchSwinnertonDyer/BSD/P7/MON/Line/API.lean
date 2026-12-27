module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line.Link
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line.Artin.Profinite

/-!
# Artin reciprocity for ℓ-adic characters
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line

open CFT

variable {K : Type} [Field K] [NumberField K] [Places K]
variable {F : Type} [NontriviallyNormedField F] [LocalFld F]

theorem exists_idele (θ : GalAbs K →* Fˣ) (h : Continuous θ) :
    ∃ A : Ide K →* Fˣ, Continuous A ∧ TrivialOnPrincipal A ∧ Linked θ A := by
  exact Artin.exists_idele θ h

theorem exists_gal (A : Ide K →* Fˣ) (h : Continuous A) (hp : TrivialOnPrincipal A) :
    ∃ θ : GalAbs K →* Fˣ, Continuous θ ∧ Linked θ A := by
  exact Artin.exists_gal A h hp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line
