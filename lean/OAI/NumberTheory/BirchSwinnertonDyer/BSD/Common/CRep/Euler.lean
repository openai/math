module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.LocalEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTEuler.GlobalImpl

/-!
Euler length identities used in proving Poitou–Tate duality.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep

theorem eulerCompact {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
    (M : CRep ℤ (GalS K S)) [DiscreteTopology M] (h : Admissible S M) (r : Ref K) :
    Nat.card (M.Hc r 1) * Nat.card (M.Hc r 3) = Nat.card (M.Hc r 2) := by
  exact PTEuler.eulerCompact r M h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
