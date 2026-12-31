module

public import OAI.Geometry.PlaneColoring.Sixfold.TileCatalog
public import OAI.Tactic.FiniteModel.Certificate

/-!
The wheel rules entail each query in the tile atlas. `TileVerdict` deduces soundness of the atlas.
-/

public section

namespace OAI.Geometry.PlaneColoring.Sixfold.TileVerified

#finite_model_setup Wheel.Rules => tileQuery from "FiniteModel/Tile"

end OAI.Geometry.PlaneColoring.Sixfold.TileVerified
