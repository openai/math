module

public import OAI.Geometry.PlaneColoring.Sixfold.WheelCandidate
import OAI.Geometry.PlaneColoring.Sixfold.Cut.Derived
import OAI.Geometry.PlaneColoring.Sixfold.TileVerdict

namespace OAI.Geometry.PlaneColoring.Sixfold.Cut

/-- The tile atlas used by the finite derivation agrees (definitionally)
with the one certified separately; together they yield the exclusion. -/
public theorem impossible : World → False :=
  derived sound
