module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Execute
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Remove
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Remove

/-!
# Removal accessor
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

theorem remove_eq : Ribbon.remove = fun C X Y b => Branch.removal b C X Y := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
