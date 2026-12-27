module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BrauerArtinDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Br.Global

/-!
# Artin reciprocity for Galois characters
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

theorem exists_artinLift {K : Type} [Field K] [NumberField K] [Places K]
    (χ : GalAbs K →* Multiplicative (AddCircle (1 : ℚ)))
    (hχ : IsOpen (χ.ker : Set (GalAbs K))) :
    Nonempty (ArtinLift χ) := by
  exact Br.Char.artinLift ⟨χ,hχ⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
