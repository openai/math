module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Surface.Pool
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Surface.PoolImpl

/-!
# Existence of the ordinary seed correspondence
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open Common P2 Filter


lemma Surface.exists_pool (X : Surface) :
    ∃ P : X.Pool, ∀ᶠ q in cofinite, P.Valid q := by
  exact X.exists_pool_impl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
