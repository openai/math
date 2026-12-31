module

public import OAI.Geometry.PlaneColoring.Sixfold.Atlas.TileBridge
public import OAI.Geometry.PlaneColoring.Sixfold.TileCatalog
import OAI.Geometry.PlaneColoring.Sixfold.TileVerified
import OAI.Geometry.PlaneColoring.Sixfold.WheelGuarantee

/-!
# All Sixfold tiles are certified
-/

namespace OAI.Geometry.PlaneColoring.Sixfold

public theorem sound : atlas.Sound :=
  Atlas.Certificate.sound (T := atlas) @TileVerified.valid World.emits

end OAI.Geometry.PlaneColoring.Sixfold
