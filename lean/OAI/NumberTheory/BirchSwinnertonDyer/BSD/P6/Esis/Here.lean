module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldArch

/-!
# Standard embedding for Plate geometry
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis

open BSD.Common

abbrev here : ℚ →+* ℂ := qbarComplex.toRingHom.comp (algebraMap ℚ (AlgebraicClosure ℚ))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis
