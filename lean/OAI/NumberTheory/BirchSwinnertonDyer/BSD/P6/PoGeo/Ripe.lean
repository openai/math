module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Eligible
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Packet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.RipeProof

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate

namespace BSD.P6.PoGeo

/-- With the arithmetic detection rule as input, every eligible
realization occurs (up to twist) inside one supporting the full
column/tag construction. -/
public theorem piece_ripe {V : Type} [AddCommGroup V] [Module ℚ V]
    (h : ToricRule) (X : Rzn V) (hx : X.Eligible) :
    ∃ (b : ℤ) (Y : Rzn.Obj), (X.twist b).Piece Y.X ∧ Ripe Y.X := by
  exact reserve_ripe h X hx

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo
