module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Macros
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Conjugation

/-!
# Scaled pin inverse for steps

`returns` transfers the scaled inverse property to the leg model.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

variable {C : Context} (W : WX C)

theorem returns : W.station.Returns := by
  exact W.reprintReturns

instance : W.station.Returns := W.returns

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
