module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Columns
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Verse
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Shuttle.Supply
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.CritBK

/-! Proof of critical detection. See Vigour. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch Brand
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

variable {E : EC ℚ} {S : Finset Primes} {p : Primes} {τ : Branch p}
    {y : E.cofShape → ℤ}

lemma Verse.mult_zero_proof {d : Λ p}
    (h : E.Verse y p (wind τ) S d 0) (hp : p ∈ S) : d = 0 := by
  by_contra hn
  obtain ⟨j⟩ := (inferInstance : Nonempty (Warp p))
  obtain ⟨f,ht,hf,hz⟩ := Shuttle.sample E hp τ j hn
  obtain ⟨K,hK⟩ := (ht.eventually_triv (continuous_wind τ)).exists
  -- The zero z can be presented locally by the empty sum.
  have hv := h _ _ ht
  rw [rinse_zero] at hv
  have he := (pass_bk_iff (z := 0) (j := j) (c := fun _ : Fin 0 => 0) (t := Fin.elim0)
    (by simp) y (Port.sees_of_res (pushC f (wind τ)) hK) _).mp hv 1
  refine mul_ne_zero hf hz ?_
  simpa using he.symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
