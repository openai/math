module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.Weights
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.DiskTransport


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `fee` packaged with elementary properties. -/
noncomputable def feePack (X : LocalRep p ι) : {c : ℝ // 0 ≤ c ∧ (X.IsCris → c = 0)} := by
  exact X.edgeFeePack

/-- Fixed constant in the pole estimate for transport over a single degree. -/
@[expose] noncomputable def fee (X : LocalRep p ι) : ℝ :=
  X.feePack.val

lemma fee_nonneg (X : LocalRep p ι) : 0 ≤ X.fee :=
  X.feePack.property.1

lemma IsCris.fee_eq_zero {X : LocalRep p ι} (h : X.IsCris) : X.fee = 0 :=
  X.feePack.property.2 h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep
