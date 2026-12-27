module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Earn.Profit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Central


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch Brand
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

open P4 SampleSeed

variable {E : EC ℚ} {B : Basin} {S : Finset Primes} {U : Office S} {n : ℕ}

theorem Earn.Match.center {t : E.Earn B S U} (m : t.Match) (hr : E.rank = 0) :
    E.entireL 1 ≠ 0 ∧ ‖E.entireL 1‖ = E.B := by
  obtain ⟨q,r,h⟩ := t.central hr
  suffices q = 1 from Center.one.mp (this ▸ r)
  apply eq_of_norms r.nn zero_le_one
  intro p
  obtain ⟨_,hd,⟨j,rfl⟩,w⟩ := (h p).pin 1
  -- Choose weight p^j * period * p = (p−1) p^i
  -- with i ≥ 1 (i = j+2 at p=2).
  have ge : 2 ≤ 0 + p.val^j * Brand.period p * p.val := by
    rw [zero_add]
    exact le_trans p.prop.two_le (Nat.le_mul_of_pos_left _ hd)
  specialize w _ ge
  rw [m.2 _ ge, Pi.zero_apply,rate_zero] at w
  rw [← w.resolve_right (fun e => e.2 rfl)]
  simp [finiteNorm,rate_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
