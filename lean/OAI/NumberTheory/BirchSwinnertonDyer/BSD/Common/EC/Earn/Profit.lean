module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Earn.Bullion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.SampleGiven


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch Brand
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

open P4 SampleSeed Interpolation Filter

namespace Earn
variable {E : EC ℚ} {B : Basin} {S : Finset Primes} {U : Office S} {n : ℕ}
variable (t : E.Earn B S U)

lemma payout (hn : 2 ≤ n) : Tags (t.ticket n) ((ell E).q B S n) := by
  obtain ⟨w,e⟩ := t.reads hn ((t.raw hn).computes
    ((ell E).charge_eq_inc_given B n (by omega) (by rintro _ h; cases h; exact t.peer)))
  change _ = (ell E).q B S n at e
  exact e ▸ w.tags

def Match : Prop :=
  P5.Realizes ((ell E).pot B S) (ell E).euler.L ((ell E).exponent + 1) ∧
    ∀ n, 2 ≤ n → t.ticket n = 0

variable {t} {d : ℕ}

lemma Step.bound (h : t.Step 2 d) : BoundedDenom ((ell E).q B S) := by
  obtain ⟨N,hN,e⟩ := bound_progression (fun _ : Unit => t.ticket)
    (fun _ hp _ _ le => t.nonneg hp le)
    (fun m _ => h.2 m)
  exact ⟨2,d,N,h.1,hN,Eventually.of_forall fun m => e m () _ (t.payout (by omega))⟩

lemma Step.absolute (h : t.Step 2 d) (hd : B.degree (GS.Gm ℚ) = 0) : t.Match := by
  have r := (ell E).realizes B t.here hd h.bound
  exact ⟨r,fun n hn => ((t.payout hn).eq_iff Tags.one).mp
    ((ell E).q_of_realizes B t.here hd r (by omega))⟩

theorem absolute (t : E.Earn B S U) (hd : B.degree (GS.Gm ℚ) = 0) : t.Match := by
  obtain ⟨_,h⟩ := steps (fun _ : Unit => t) le_rfl
  exact (h ()).absolute hd

end Earn

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
