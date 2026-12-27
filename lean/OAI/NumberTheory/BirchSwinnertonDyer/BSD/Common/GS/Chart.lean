module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Primitive
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Log
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Continuous
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.IsKummer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SemiAV

/-!
# Local comparison criterion

The logarithm relation characterizing the Lie chart, and collected
local properties of a Tate representation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped TensorProduct

namespace BSD.Common.GS

open Hodge

variable {p : Nat.Primes} (K : Base p) (Y : GS K) [Y.IsSemiAV]

def IsLieChart (L : Tangent K (Y.VpRep p) ≃ₗ[K] Y.Lie) : Prop :=
  ∀ (x : Y.bounded) (c), Y.IsKummer p x.val c →
    HasLog K (Y.VpRep p) (fun g => (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] c g) (L.symm (Y.padicLog x))

structure LieComparison : Prop where
  isPotST : IsPotST K (Y.VpRep p)
  isDR : IsDR K (Y.VpRep p)
  weights : Weights K (Y.VpRep p) 0 1
  noCrisFixed : NoCrisFixed K (Y.VpRep p)
  exists_chart : ∃ L, Y.IsLieChart K L
  hasPrimitive_st (x c) : Y.IsKummer p x c →
    HasPrimitive .st K (Y.VpRep p) (fun g => (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] c g)

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
