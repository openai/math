module

public import OAI.NumberTheory.Langlands.AG.WP.Geometry
public import OAI.NumberTheory.Langlands.AG.WP.Normal

import OAI.NumberTheory.Langlands.AG.WPProof
import OAI.NumberTheory.Langlands.AG.Grass.Closure
import OAI.NumberTheory.Langlands.AG.AmpleClosure

/-! Geometry API -/

public section
namespace OAI.NumberTheory.Langlands.AG.WP

theorem api : API := by
  exact @prove_API Grass.api ampleAPI

theorem normalAPI : NormalAPI := by
  exact @prove_NormalAPI Grass.api ampleAPI

end OAI.NumberTheory.Langlands.AG.WP

namespace OAI.NumberTheory.Langlands.AG.Concrete

attribute [scoped instance] WP.api WP.normalAPI

end OAI.NumberTheory.Langlands.AG.Concrete
