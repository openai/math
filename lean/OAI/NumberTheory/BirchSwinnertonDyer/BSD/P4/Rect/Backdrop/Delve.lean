module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Furnace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Vent
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Vent

/-! # Access to marker recipe -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop
variable {C : Context} (D : Backdrop C) (Y : Primary)

theorem vent_eq (p c a) : D.vent Y p c a = D.nozzle Y p c a := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop
