module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Meter
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Laminate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Laminate

/-!
# Access to the laminate gauges
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop

variable {C : Context} (D : Backdrop C)

theorem load_base (j p) : D.baseGauge j p = Laminate.load.base D j p := by
  rfl

theorem load_hot (Y p) : D.hotGauge Y p = Laminate.load.hot D Y p := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop
