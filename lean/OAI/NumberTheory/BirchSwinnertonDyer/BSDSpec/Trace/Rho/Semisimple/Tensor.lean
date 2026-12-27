module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.CompactAPI

/-!
# Tensor product theorem

Standalone export, so users don't need the compact forms / algebraic groups
API (`OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.CompactAPI`).
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho

public lemma Semisimple.tprod {G : Type} [Group G] {A B : Rho G}
    (hA : A.Semisimple) (hB : B.Semisimple) : (A.tprod B).Semisimple := by
  exact semisimple_tprod hA hB

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho
