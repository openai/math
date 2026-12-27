module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Pair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.HighOn.Activation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.ChargeAccessor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleFrames.Circle


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed
open Common P4 Interpolation

theorem charge_eq_inc_given (Y : SampleSeed) (B : Basin) (n : ℕ) (hn : 0 < n)
    (hy : ∀ E, Y = ell E → E.HasPeer) :
    Y.charge B n = Lambda.inc (Y.w n * B.degree (GS.Gm ℚ)) :=
  by
    have := HighOn.enabled
    rw [charge_eq]
    exact SampleFrames.weight B Y n hn hy

variable (Y : SampleSeed) (n : ℕ) (ms : Y.coeff.ι → Symbol (Y.obj n))

section Positive

variable (hn : 0 < n) (hb : ∀ i, (ms i).Backed) (hk : ∀ i, (ms i).BK)
variable (hd : Y.period n ms ≠ 0) (hf : ∃ p, Y.ready n p)
include hn hb hk hd hf

theorem computes_bk_given {S : Finset Nat.Primes} (hS : Y.Here S) (B : Basin)
    (hy : ∀ E, Y = ell E → E.HasPeer) :
    (∀ p, Y.ready n p ∧ LinearIndependent ℚ_[p] (fun i => (ms i).z p)) ∧
    ∀ T, Y.Supports T →
      Computes (Y.q B S n) ‖(Y.euler.without T).L n‖
        (Y.period n ms) (Y.bill n ms T) := by
  obtain ⟨r,_,h⟩ := Y.rawComputes_bk n ms hn hb hk hd (fun _ => hf) hS B
  exact ⟨r,fun T ht => (h T ht).computes (Y.charge_eq_inc_given B n hn hy)⟩

end Positive

variable (hn : Y.major n) (hb : ∀ i, (ms i).Backed) (hd : Y.period n ms ≠ 0)
include hn hb hd

theorem computes_given (hf : ∃ p, (Y.obj n).Full p)
    {S : Finset Nat.Primes} (hS : Y.Here S) (B : Basin)
    (hy : ∀ E, Y = ell E → E.HasPeer) :
    ∀ T, Y.Supports T →
      Computes (Y.q B S n) ‖(Y.euler.without T).L n‖
        (Y.period n ms) (Y.valuation n ms T) :=
  fun T ht => ((Y.rawComputes n ms hn hb hd (fun _ => hf) hS B).2.2 T ht).computes
    (Y.charge_eq_inc_given B n hn.pos hy)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed
