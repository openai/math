module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Catalog
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Catalog.Spec

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2

variable {R : Realization} [R.World] {M : ModelPlan}

/-- Short operations and exactness specification; see accessor. -/
public def Catalog.Extra : Catalog R M ⊤ → Prop := by
  exact Catalog.Spec

/-- A catalog with short operations and exactness (the latter only as requested by the plan). -/
public structure ModelData (R : Realization) [R.World] (M : ModelPlan) where
  catalog : Catalog R M ⊤
  extra : catalog.Extra

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
