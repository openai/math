module

public import OAI.NumberTheory.Langlands.AG.Dormant.Sleep.Moon

import OAI.NumberTheory.Langlands.AG.EtaleAtlas

/-!
# Atlas input implementation
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Concrete

@[scoped instance 100]
theorem dormantAtlasInput (k : Type) [Field k] : Dormant.Sleep.AtlasInput k where
  affine U _ := exists_affine_atlas U
  through hx h hy := exists_flat_cover_common hx h hy

end Concrete
end OAI.NumberTheory.Langlands.AG
