module

public import OAI.NumberTheory.Langlands.AG.NormalAPI

import OAI.NumberTheory.Langlands.AG.Seed.FieldBuild
import OAI.NumberTheory.Langlands.AG.FinNorm.FiniteEnd

/-! Closure of basic normalization. -/

public section

namespace OAI.NumberTheory.Langlands.AG

variable (k : Type) [CommRing k]

theorem fieldNormalizationAPI : FieldNormalizationAPI k := by
  exact Seed.field k

theorem finiteNormalizationAPI : FiniteNormalizationAPI k := by
  exact FinNorm.done k

namespace Concrete
attribute [scoped instance] fieldNormalizationAPI finiteNormalizationAPI
end Concrete

end OAI.NumberTheory.Langlands.AG
