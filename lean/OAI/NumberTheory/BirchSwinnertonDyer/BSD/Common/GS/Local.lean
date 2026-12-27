module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Chart

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Assembly


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open scoped TensorProduct

namespace BSD.Common.GS

open Hodge

variable {p : Nat.Primes} (K : Base p) (Y : GS K) [Y.IsSemiAV]

theorem lieComparison : LieComparison K Y := by
  exact Y.comparisonImpl K

/-- Identification of the de Rham tangent by Kummer logarithms. -/
def lieChart : Tangent K (Y.VpRep p) ≃ₗ[K] Y.Lie :=
  (Y.lieComparison K).exists_chart.choose

theorem isLieChart : IsLieChart K Y (Y.lieChart K) :=
  (Y.lieComparison K).exists_chart.choose_spec

theorem hasLog (x : Y.bounded) (c) (hc : Y.IsKummer p x.val c) :
    HasLog K (Y.VpRep p) (fun g => (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] c g)
      ((Y.lieChart K).symm (Y.padicLog x)) :=
  Y.isLieChart K x c hc

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
