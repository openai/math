module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.SpectatorRibbon
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LawsImpl

/-!
# Exteriority for the ribbon wide systems
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.More

/-- All wire operations are exterior on plain spectators. -/
theorem laws {C : Context} {X Y : Ribbon} {D : C.R.Rect} (h : More C X D Y) :
    h.Laws := by
  exact h.laws_impl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.More
