module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic.Law
import OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic.Potential

/-!
Closure interface for Mosaic.
-/

public section

set_option autoImplicit false
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic

theorem law : Theorem := by
  exact of_guard guard_proved

end OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic
