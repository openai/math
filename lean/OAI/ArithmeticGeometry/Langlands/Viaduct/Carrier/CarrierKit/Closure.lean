module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.CarrierKit.Theorem
public import OAI.ArithmeticGeometry.Langlands.Viaduct.TierAPI
import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Landing
import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.OutfitClosure
import OAI.ArithmeticGeometry.Langlands.Viaduct.Tackle.Closure

/-!
# Closure: Carrier
-/

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

public theorem CarrierKit.proved [TierKit] [MixedKit] : CarrierKit := by
  have := outfit
  have := Tackle.modification
  exact carrierKit_of_outfit

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
