module

public import OAI.NumberTheory.Langlands.AG.AmpleAPI
public import OAI.NumberTheory.Langlands.AG.EmbeddingAPI
public import OAI.NumberTheory.Langlands.AG.DescentAPI
public import OAI.NumberTheory.Langlands.AG.PerfectEmbedAPI.PerfectEmbed

import OAI.NumberTheory.Langlands.AG.Reduction
import OAI.NumberTheory.Langlands.AG.PerfectEmbedProof
import OAI.NumberTheory.Langlands.AG.MoreEmbedding
import OAI.NumberTheory.Langlands.AG.GrassProperties
import OAI.NumberTheory.Langlands.AG.AffineChart
import OAI.NumberTheory.Langlands.AG.AffineDescent
import OAI.NumberTheory.Langlands.AG.MorphismsClosed

/-! # Closure of elementary ampleness APIs (see also ExtensionClosure) -/

namespace OAI.NumberTheory.Langlands.AG

local instance pp (k : Type) [CommRing k] : ProperProj k where
  proper X ι :=
    Grass.Build.proper (by intro A x; rw [QC.free_obj]; infer_instance) 1
  coord X _ _ i := ProjSpace.affine_coord X i

public theorem ampleAPI : AmpleAPI := by
  exact (reduce_ample ProperProj.proper).1

public theorem embeddingAPI : EmbeddingAPI := by
  exact (reduce_ample ProperProj.proper).2.1

public theorem ampleDescent : AmpleDescent := by
  exact (reduce_ample ProperProj.proper).2.2

public theorem perfectEmbedAPI : PerfectEmbedAPI := by
  have := ampleAPI
  exact perfectEmbedProof

namespace Concrete
attribute [scoped instance] ampleAPI embeddingAPI ampleDescent perfectEmbedAPI
end Concrete

end OAI.NumberTheory.Langlands.AG
