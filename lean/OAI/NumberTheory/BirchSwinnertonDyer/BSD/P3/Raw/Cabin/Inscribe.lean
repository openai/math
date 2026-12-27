module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Title
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.StudioFilm

/-!
# Existence of calibrated inscriptions
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin

variable {C : P4.Context}

theorem exists_inscriber (b : Cabin C) : Nonempty b.Inscriber := by
  exact ⟨b.printing⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin
