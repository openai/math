module

public import OAI.Geometry.Langlands.EF.Tile.TagAPI
public import OAI.Geometry.Langlands.EF.Tag.API
import OAI.Geometry.Langlands.EF.Tag.Finalize
import OAI.Geometry.Langlands.EF.Tag.Cell.CellProof
import OAI.Geometry.Langlands.EF.Tag.StepProof
import OAI.Geometry.Langlands.EF.SplitClosure
import OAI.Geometry.Langlands.EF.Compactor.DSLClosure
import OAI.Geometry.Langlands.EF.UniversalClosure

/-!
# Tag removal from the Tile theorem
-/

namespace OAI.Geometry.Langlands.EF.Tag

public theorem of_tile {k : ℕ} (hk : 1 ≤ k) (tile : Tile.Exists k) : Theorem k := by
  have := splitAPI
  exact from_cells hk (Cell.of_tile hk tile) stepTheorem universalTheorem

end OAI.Geometry.Langlands.EF.Tag
