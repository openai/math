module

public import OAI.Geometry.Langlands.EF.Tile.TagAPI
public import OAI.Geometry.Langlands.EF.CurrencyAPI
import OAI.Geometry.Langlands.EF.Tile.Synthesis
import OAI.Geometry.Langlands.EF.Compactor.DSLClosure

public section

namespace OAI.Geometry.Langlands.EF.Tile

theorem exists_of_currency {k : ℕ} (_hk : 0 < k) (_h : CurrencyExists k) : Tile.Exists k := by
  obtain ⟨cp⟩ := Compactor.API.exists_compactor
  exact synthesis _h cp

end OAI.Geometry.Langlands.EF.Tile
