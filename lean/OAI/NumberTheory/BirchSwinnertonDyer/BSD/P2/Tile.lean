module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Package
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Geo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tile.TileImpl


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

public theorem tile_exists {ι : Type} [Fintype ι] [Nonempty ι]
    (u : Factorial) (P : ι → Pencil) (hgeom : ∀ i, (P i).IsGeom) :
    Nonempty (TilePackage.{0} u P) := by
  exact Tile.exists_tile u P hgeom

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
