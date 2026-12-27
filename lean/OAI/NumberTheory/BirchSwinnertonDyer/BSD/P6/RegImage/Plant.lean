module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Basic

/-!
# Algebra structure on puncture
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage

open Common Plate

/-- The chosen sap ring is a ℚ-algebra. -/
scoped instance sapAlgebra (E : EC ℚ) : Algebra ℚ E.sap.S := E.sap.a.toAlgebra

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage
