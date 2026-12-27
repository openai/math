module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed.Film
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SeedRaster

/-!
# Raw-reading gauge

For an arbitrary coefficient use sectorwise matrices in an arch band in one eye.
See `Seed.Raster` for the specific choice of integer lifts.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P4.Mixed
open P2 Log

namespace Test

variable {R : Realization} [R.World] (u : Test R)

abbrev raster (Z : Coeff) : Seed.Raster := ⟨Z, u.p, u.n⟩

/-- Sectorwise Galois action on the slot in the test. -/
def gauge (Z : Coeff) : u.reel Z.ι ⟶ u.reel Z.ι :=
  u.eye.map ((u.raster Z).disk R u.r.x u.r.s u.r.t true)

/-- The raw reading (arch band) followed by the gauge. -/
abbrev scan (Z : Coeff) := u.read Z.ι ≫ u.gauge Z

abbrev J (Z : Coeff) := imageSubobject (u.scan Z)

end BSD.P4.Mixed.Test

end OAI.NumberTheory.BirchSwinnertonDyer
