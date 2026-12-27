module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Thrift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Central


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch Brand
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

open P4 SampleSeed

variable {E : EC ℚ}

theorem Mint.compare (h : E.Mint) (B : Basin) (hr : E.rank = 0)
    (A : EC ℚ) (ha : A.rank = 0) :
    ∃ q, E.Center q ∧ A.Center q := by
  apply h.twin B (hasPeer_zero hr) (hasPeer_zero ha)
  intro S I a b
  obtain ⟨q,hq,w⟩ := (b.t b.base).central hr
  obtain ⟨r,h',v⟩ := (b.t ⟨A,a⟩).central ha
  have e := eq_of_norms hq.nn h'.nn (fun p => (b.compare (w p) (v p)).1)
  exact ⟨_,hq,e.symm ▸ h'⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
