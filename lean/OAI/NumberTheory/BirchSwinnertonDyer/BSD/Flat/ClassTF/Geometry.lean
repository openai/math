module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Modular
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift.Midpoint

/-!
Midpoint extension for modular tensor functionals.
For full CAT extension combine with Tensor.Extension.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat

theorem ClassTF.modular_midpoint (K : Type) [Field K] [NumberField K] :
    (ClassTF.modular K).Midpoint := by
  exact Lift.modular_midpoint K

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
