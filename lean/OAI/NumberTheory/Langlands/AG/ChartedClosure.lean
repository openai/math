module

public import OAI.NumberTheory.Langlands.AG.ChartBuild.Atlas
public import OAI.NumberTheory.Langlands.AG.DimAPI
public import OAI.NumberTheory.Langlands.AG.Extra
public import OAI.NumberTheory.Langlands.AG.EtaleModelAPI.EtaleModel

import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.PerfectDescentClosure
import OAI.NumberTheory.Langlands.AG.AffineLimitSpreadClosure
import OAI.NumberTheory.Langlands.AG.ChartBuild.SmallCovers
import OAI.NumberTheory.Langlands.AG.ChartedDimension
import OAI.NumberTheory.Langlands.AG.AffineDescent
import OAI.NumberTheory.Langlands.AG.MorphismsRed
import OAI.AlgebraicGeometry.Langlands.Morphisms

/-! # Charted geometry closure -/

namespace OAI.NumberTheory.Langlands.AG

open ChartBuild

variable (k : Type) [Field k]

attribute [local instance]
  ampleAPI embeddingAPI perfectEmbedAPI perfectAmpleAPI affineSpreadLaw

public theorem chartBasics : Basics k := by
  exact {
    red h := redImmersion closedImm_red h
    closed p _ _ _ _ _ _ h := h.perfection p
    affine p _ _ _ X _ := Space.perfection.affine_proj p X }

attribute [local instance] chartBasics

public theorem chartCovers : Covers k := by
  exact mkCovers closedImm_red

attribute [local instance] chartCovers

public theorem chartedExtra : ChartedExtra k := by
  exact extra

public theorem etaleModelAPI : EtaleModelAPI k := by
  exact etale

public theorem chartedAPI : ChartedAPI k := by
  have : Preserve k := {
    sep p _ _ _ _ _ _ h := h.perfection p
    uc p _ _ _ _ _ _ h := h.perfection p }
  exact api

public theorem chartDim : ChartDimAPI k := by
  have := chartedAPI k
  exact chartDimAPI

end OAI.NumberTheory.Langlands.AG

namespace OAI.NumberTheory.Langlands.AG.Concrete
public section
attribute [scoped instance]
  chartDim chartedExtra etaleModelAPI chartBasics chartCovers
end
end OAI.NumberTheory.Langlands.AG.Concrete
