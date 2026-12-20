module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Coords

/-! # Upgrading over existing core instances

Bundle the data to add a higher instance with lower instances
preserved definitionally. Use with `letI` (or local instance
attribute, making sure to mark its definition
`@[instance_reducible]`).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

/-- Data of a `Here` upgrade over `Core`. -/
structure HereData (W : Coh) where
  places : RP → W.Place
  weight (r) : (places r).weight = 1
  extended (r) : (places r).Extended
  coprime {r q} : r ≠ q → (places r).Coprime (places q)

@[instance_reducible]
def HereData.here {W : Coh} [W.Core] (d : W.HereData) : W.Here where
  places := d.places
  weight := d.weight
  extended := d.extended
  coprime := d.coprime

@[instance_reducible]
def ZoneKit.zonal {W : Coh} [W.Here] (k : W.ZoneKit) : W.Zonal where
  kit := k

/-- Data of a `Coords` upgrade over `Here`. -/
structure AddCoords (W : Coh) [W.Here] where
  kit : W.ZoneKit
  linear : W.Linear KB
  lit : W.Lit ⊤
  agrees : @Lit.Agrees W kit.zonal linear lit

@[instance_reducible]
def AddCoords.coords {W : Coh} [W.Here] (d : W.AddCoords) : W.Coords where
  toZonal := d.kit.zonal
  toLinear := d.linear
  coords := d.lit
  agrees := d.agrees

/-- Data of a `Coords` upgrade over `Core`. -/
structure CoordsData (W : Coh) [W.Core] where
  here : W.HereData
  more : @AddCoords W here.here

@[instance_reducible]
def CoordsData.coords {W : Coh} [W.Core] (d : W.CoordsData) : W.Coords :=
  let := d.here.here
  d.more.coords

end OAI.NumberTheory.BSD.RADCOM.Coh
