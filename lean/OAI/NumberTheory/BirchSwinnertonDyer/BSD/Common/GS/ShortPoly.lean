module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FaltingsShort

/-!
# Characteristic polynomial on torsion
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Polynomial

namespace BSD.Common.GS

/-- Characteristic polynomial on p-torsion, viewed over the algebraic closure. -/
noncomputable def shortPoly {K : Type} [Field K] [CharZero K] (A : GS K) [A.IsAV]
    (p : Nat.Primes) (σ : GalAbs K) : Polynomial (AlgebraicClosure (ZMod p)) :=
  (A.ρₙ p σ).toLinearMap.charpoly.map (algebraMap _ _)

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
