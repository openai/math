module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Properties
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilRes

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DescentProps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Stable
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BaseChange

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS

variable (K : Type) [Field K] [PerfectField K]
variable {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L]
variable (X : GS L) [HasRes K X]

theorem res_finiteType_impl [X.FiniteType] : (X.res K).FiniteType := by
  have := FiniteType.of_iso (X.resSplit (RingPushout.embeddings K L (AlgebraicClosure K)))
  exact .of_bc _ (algebraMap K (AlgebraicClosure K))

theorem res_isAV_impl [X.IsAV] : (X.res K).IsAV := by
  have := IsAV.of_iso (X.resSplit (RingPushout.embeddings K L (AlgebraicClosure K)))
  exact .of_bc _ (algebraMap K (AlgebraicClosure K))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
