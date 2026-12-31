module

public import OAI.Geometry.Langlands.EF.CurrencyAPI
public import OAI.Geometry.Langlands.EF.Tag.API
import OAI.Geometry.Langlands.EF.Tag.CoreClosure
import OAI.Geometry.Langlands.EF.Tile.TagClosure

@[expose] public section

namespace OAI.Geometry.Langlands.EF.Tag

theorem remove (k : ℕ) (hk : 1 ≤ k) (h : CurrencyExists k) : Theorem k := by
  exact of_tile hk (Tile.exists_of_currency hk h)

end OAI.Geometry.Langlands.EF.Tag
