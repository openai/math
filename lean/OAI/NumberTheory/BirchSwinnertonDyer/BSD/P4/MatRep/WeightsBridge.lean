module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.D
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.Weights
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.Weights

/-!
# Bridge between frame weight predicates and general period modules
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep

open BSD.Common

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι] (X : LocalRep p ι) (lo hi : ℤ)

lemma isDR_iff : X.IsDR ↔ Hodge.IsPotST (Hodge.base p) X.V := by
  rfl

lemma isCris_iff : X.IsCris ↔ Hodge.IsCris (Hodge.base p) X.V := by
  rfl

lemma drWeights_iff :
    X.DRWeights lo hi ↔ X.IsDR ∧ Hodge.Weights (Hodge.base p) X.V lo hi := by
  rfl

lemma totalWeight_eq : X.totalWeight = Hodge.totalWeight (Hodge.base p) X.V := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep
