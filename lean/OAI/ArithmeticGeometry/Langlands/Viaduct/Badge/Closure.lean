module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Stability
import OAI.ArithmeticGeometry.Langlands.Viaduct.Badge.Reduction
import OAI.NumberTheory.Langlands.WireRealizationClosure

/-!
# Badge closure

Supplies stabilization from array laws via finite matching dances.
-/

public section

set_option autoImplicit false
namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Badge

open NumberTheory.Langlands

theorem stability : Stability := by
  exact @reduce HasWireRealizations.proved HasWireExtensions.proved

end OAI.ArithmeticGeometry.Langlands.Viaduct.Badge
