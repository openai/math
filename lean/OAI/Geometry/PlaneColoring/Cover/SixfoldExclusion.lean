module
public import OAI.Geometry.PlaneColoring.LocalPalettes
public import OAI.Geometry.PlaneColoring.Cover.PersistenceAndRecurrence
import OAI.Geometry.PlaneColoring.Sixfold.Cut.Obstruction

public section

namespace OAI.Geometry.PlaneColoring.Cover

/-- At most five closed color regions meet at any point. -/
theorem palette_card_le_five (H : Cover) [H.Good] (x : ℂ) : (H.M x).card ≤ 5 :=
  Sixfold.of_no_world Sixfold.Cut.impossible H x

end OAI.Geometry.PlaneColoring.Cover
