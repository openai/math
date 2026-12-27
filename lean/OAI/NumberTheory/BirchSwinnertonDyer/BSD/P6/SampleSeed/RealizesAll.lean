module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.SplitBase
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.PeerActual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split.FromBinary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Earn.Profit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.SampleGiven


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed

open Common P4 P5 Interpolation

structure Recovers (Y : SampleSeed) (B : Basin) (S : Finset Nat.Primes) : Prop where
  degree : B.degree (GS.Gm ℚ) = 0
  realizes : Realizes (Y.pot B S) Y.euler.L (Y.exponent + 1)
  peer (E) : Y = ell E → E.HasPeer
  expected (E) : Y = ell E → ∀ n : ℕ, 2 ≤ n → ∃ p, Y.ready n p

def Recovery (Y : SampleSeed) (B : Basin) : Prop :=
  ∀ S, Y.Here S → Y.Recovers B S

theorem recovers_all (Y : SampleSeed) (B : Basin) : Y.Recovery B := by
  intro S hs
  cases Y with
  | ell E =>
    apply EC.Earn.one B hs E.peer
    intro U t
    have hd := B.degree_gm_zero_at S hs.1
    exact ⟨hd,(t.absolute hd).1,by rintro _ h; cases h; exact t.peer,fun _ _ n hn =>
      ⟨_,((ell E).ready_iff_full n hn U.key).mpr (t.full hn _)⟩⟩
  | rose =>
    exact ⟨B.degree_gm_zero_at S hs.1, Split.realizes true B hs.1, (by rintro _ e; cases e),(by rintro _ e; cases e)⟩
  | tate =>
    exact ⟨B.degree_gm_zero_at S hs.1, Split.realizes false B hs.1, (by rintro _ e; cases e),(by rintro _ e; cases e)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed
