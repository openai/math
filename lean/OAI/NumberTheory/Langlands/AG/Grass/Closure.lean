module

public import OAI.NumberTheory.Langlands.AG.Grass.API

import OAI.NumberTheory.Langlands.AG.Grass.Build.Dimension
import OAI.NumberTheory.Langlands.AG.Recover

/-! # The Grassmannian geometry API -/

public section

namespace OAI.NumberTheory.Langlands.AG.Grass

theorem api : API := by
  exact {
    representable_π := Build.rep
    scheme := fun M r => (Build.rep M r).scheme
    separated_π := Build.separated
    proper_π := Build.proper
    smooth_π := Build.smooth
    fibersPureDim_π := Build.pure_dim
    surjective_π := fun h => Build.surjective h
    closedImm_pre := Build.closedImm_pre
    closedImm_plucker := Build.plucker_closed }

end OAI.NumberTheory.Langlands.AG.Grass

namespace OAI.NumberTheory.Langlands.AG.Concrete

attribute [scoped instance] Grass.api

end OAI.NumberTheory.Langlands.AG.Concrete
