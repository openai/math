module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CY.S.Residue

/-!
# Orthogonal tails
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

namespace CY
open Common.Hodge

variable {p : Nat.Primes} {I J K : Band}

/-- High-frequency tail, via orthogonality to the finite-level subspace. -/
def S.IsTail (n : ℕ) (x : S p J) : Prop :=
  ∀ y ∈ S.level p J n, S.residue (y*x)=0

end CY
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
