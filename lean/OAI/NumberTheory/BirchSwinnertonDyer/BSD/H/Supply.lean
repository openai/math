module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Adelic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Depot.Single
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.API

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

theorem exists_supply (F : Type) [Field F] [NumberField F] [Places F] :
    Nonempty (Supply F) := by
  exact Depot.result (protoExists F)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
