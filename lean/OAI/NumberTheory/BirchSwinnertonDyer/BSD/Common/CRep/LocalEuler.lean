module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Compact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Admissible
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTEuler.LocalImpl

/-!
Euler length identities used in proving Poitou–Tate duality.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep

theorem eulerLocal (p : Nat.Primes)
    {F : Type} [NontriviallyNormedField F] [LocalFld F] [NormedAlgebra ℚ_[p] F]
    (M : CRep ℤ (GalAbs F)) [DiscreteTopology M] [Finite M] :
    (Nat.card (M.H 0) : ℝ) * Nat.card (M.H 2) =
      ‖(Nat.card M : F)‖ ^ Module.finrank ℚ_[p] F * Nat.card (M.H 1) := by
  exact PTEuler.eulerLocal p M

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
