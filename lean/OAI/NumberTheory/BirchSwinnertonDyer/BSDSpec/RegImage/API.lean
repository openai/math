module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage.Plant
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Transfer.Proof

/-!
# Transfer for the punctured elliptic curve
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage

open BSD Common Plate
open scoped P6.RegImage

theorem transfers_sap (E : EC ℚ) : Transfers E.sap.S := by
  exact Transfer.transfers_sap E

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
