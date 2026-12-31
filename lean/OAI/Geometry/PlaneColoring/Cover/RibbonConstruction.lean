module

public import OAI.Geometry.PlaneColoring.Cover.Ribbon.Widening
import OAI.Geometry.PlaneColoring.Cover.Ribbon.Grid.Verified

public section
namespace OAI.Geometry.PlaneColoring.Cover

/-- The finite check. -/
theorem Ribbon.Grid.valid : Ribbon.Grid.Valid :=
  @Ribbon.Grid.Verified.valid

/-- Ribbon theorem package. -/
theorem ribbon_of_knots (H : Cover) [H.Good] [H.HasParity] [H.Knots] : H.Ribbon :=
  Ribbon.of_valid Ribbon.Grid.valid

end OAI.Geometry.PlaneColoring.Cover
