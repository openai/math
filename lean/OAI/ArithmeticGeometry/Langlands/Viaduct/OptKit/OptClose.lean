module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Event
public import OAI.ArithmeticGeometry.Langlands.Viaduct.TierAPI
import OAI.ArithmeticGeometry.Langlands.Viaduct.Opt.Scene

/-!
# Reading event from quadratic pressure

Relative to TierKit.
-/

public section
namespace OAI.ArithmeticGeometry.Langlands.Viaduct

theorem OptKit.proved [TierKit] : OptKit := by
  exact ⟨fun ha hm si sj _ h => Opt.scene ha si sj hm h⟩

end OAI.ArithmeticGeometry.Langlands.Viaduct
