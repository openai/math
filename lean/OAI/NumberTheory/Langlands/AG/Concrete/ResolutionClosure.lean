module

public import OAI.NumberTheory.Langlands.AG.ChowConcrete
public import OAI.NumberTheory.Langlands.Vector

import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.WP.Closure
import OAI.NumberTheory.Langlands.AG.Concrete.WPChowClosure
import OAI.NumberTheory.Langlands.ResolutionProof

/-! # Vector WP Chow resolution closure -/

public section

namespace OAI.NumberTheory.Langlands.AG.Concrete

open LatticeModifications

@[scoped instance 100]
theorem resolutionAPI (k : Type) [Field k] [ChowField k] : DirSpace.ResolutionAPI k := by
  exact DirSpace.resolutionProof k

end OAI.NumberTheory.Langlands.AG.Concrete
