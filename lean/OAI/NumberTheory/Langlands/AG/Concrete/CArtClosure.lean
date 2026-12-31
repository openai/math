module

public import OAI.NumberTheory.Langlands.AG.WK.Thickness

import OAI.NumberTheory.Langlands.AG.CArt.Complete
import OAI.NumberTheory.Langlands.AG.Net.MeshClosure

/-!
# Cartier closure
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG.Concrete

@[scoped instance 100]
theorem cartierWK (k : Type) [CommRing k] : WK.CAPI k := by
  exact CArt.complete

@[scoped instance 100]
theorem cartierThickness (k : Type) [CommRing k] : WK.Thickness k := by
  exact CArt.thickness

end OAI.NumberTheory.Langlands.AG.Concrete
