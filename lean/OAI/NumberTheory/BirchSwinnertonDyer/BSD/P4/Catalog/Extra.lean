module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Catalog.Spec
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Data
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Data

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2

variable {R : Realization} [R.World] {M : ModelPlan}

public lemma Catalog.extra_iff (C : Catalog R M ⊤) : C.Extra ↔ C.Spec := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
