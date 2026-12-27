module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Reader
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Geo

/-!
# Export rational cord as packet
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage
open BSD.Common CategoryTheory BSD.Plate BSDSpec.RegImage

/-- Read the conjugation, Galois actions and Hodge filtration off a cord. -/
@[instance_reducible]
def packet (C : Cord meshQ) : Packet where
  space := C.space
  F := C.hodge.F
  gal := C.gal
  real := C.real

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage
