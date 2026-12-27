module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.Pages
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.Packet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphGeometry

/-!
# Reading a diagram over ℚ (rational part)

Representatives of rational Betti classes are supplied via Pages.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage
open BSD.Common CategoryTheory BSD.Plate BSDSpec.RegImage



namespace RdAux

abbrev inc : Ω →+* ℂ := qbarComplex.toRingHom

abbrev parcel (D : Dia (QP ℚ)) (n t : ℤ) := packet ((D.cordNQ n).twist t)

end RdAux

namespace Layout

open RdAux
variable {D : Dia (QP ℚ)} (L : Layout D)

abbrev geo : Layout (over D) := L.bc (algebraMap ℚ Ω)

/-- Rational part of the certificate on the diagram. -/
@[instance_reducible]
def basis (n t : ℤ) : Reader.Basis models inc L.diagram n (parcel D n t) where
  rep := L.geo.rep inc n
  cocycle := L.geo.rep_cocycle
  add := L.geo.rep_add
  injective := L.geo.rep_inj
  surjective := L.geo.rep_surj

end Layout
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage
