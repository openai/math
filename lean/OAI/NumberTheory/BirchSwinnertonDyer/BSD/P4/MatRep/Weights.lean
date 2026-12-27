module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LocalRep

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.D


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep

open BSD.Common

variable {p : Nat.Primes} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The rationalization of X is de Rham. -/
def IsDR (X : LocalRep p ι) : Prop := by
  exact Hodge.IsPotST (Hodge.base p) X.V

/-- The rationalization of X is crystalline. -/
def IsCris (X : LocalRep p ι) : Prop := by
  exact Hodge.IsCris (Hodge.base p) X.V

/-- X is de Rham and its weights are in the interval [lo, hi], inclusive. -/
def DRWeights (X : LocalRep p ι) (lo hi : ℤ) : Prop := by
  exact X.IsDR ∧ Hodge.Weights (Hodge.base p) X.V lo hi

/-- For X de Rham, total weight with multiplicity. -/
noncomputable def totalWeight (X : LocalRep p ι) : ℤ := by
  exact Hodge.totalWeight (Hodge.base p) X.V

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep
