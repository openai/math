module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Event
public import OAI.ArithmeticGeometry.Langlands.Viaduct.TierAPI
import OAI.ArithmeticGeometry.Langlands.Viaduct.Loom.Fiber
import OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic.MarbleClosure
import OAI.ArithmeticGeometry.Langlands.Viaduct.Badge.Closure
import OAI.ArithmeticGeometry.Langlands.Viaduct.Coda.CollapseClosure

public section

set_option autoImplicit false

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

theorem FiberKit.proved [TierKit] [OptKit] : FiberKit := by
  exact Loom.fiber Mosaic.law Badge.stability Coda.obstruction

end OAI.ArithmeticGeometry.Langlands.Viaduct
