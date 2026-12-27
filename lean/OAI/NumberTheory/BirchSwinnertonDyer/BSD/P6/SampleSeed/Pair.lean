module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Peer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Indep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Result
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.RawComputes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.HighOn.Activation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.ChargeAccessor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleFrames.Cancel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Balance


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed
open Common P4 Interpolation

/-- Elliptic samples at twist n have the same displacement class.
Uses polarization, a rank-zero peer and external tensor. -/
theorem charge_ell_eq_given (B : Basin) (E F : EC ℚ) {n : ℕ} (h : 0 < n)
    (hE : E.HasPeer) (hF : F.HasPeer) :
    (ell E).charge B n = (ell F).charge B n :=
  by
    have := HighOn.enabled
    rw [charge_eq, charge_eq]
    exact SampleFrames.same B E F h hE hF

variable (Y : SampleSeed) (n : ℕ) (ms : Y.coeff.ι → Symbol (Y.obj n))

variable {S : Finset Nat.Primes}

/-- The arithmetic exponent and period-adjusted sample value
encode the displacement class. For any two samples with the same
class (notably, an elliptic pair at a common positive twist),
this already computes a ratio by a finite product, whether or not
one knows finite support of the individual exponents. -/
theorem rawComputes_bk
    (hn : 0 < n) (hb : ∀ i, (ms i).Backed) (hk : ∀ i, (ms i).BK)
    (hd : Y.period n ms ≠ 0)
    (hf : (∀ p : Nat.Primes, LinearIndependent ℚ_[p] (fun i => (ms i).z p)) → ∃ p, Y.ready n p)
    (hs : Y.Here S) (B : Basin) :
    (∀ p, Y.ready n p ∧ LinearIndependent ℚ_[p] (fun i => (ms i).z p)) ∧
    InnerProductSpace.HarmonicAt (P3.Potential.regular (Y.pot B S)) n ∧
    ∀ T, Y.Supports T →
      RawComputes (Y.charge B n) (ratio (Y.pot B S) Y.euler n) ‖(Y.euler.without T).L n‖
        (Y.period n ms) (Y.bill n ms T) :=
  by
    have := HighOn.enabled
    obtain ⟨all,h⟩ := score hn hb hk hd hf hs B
    exact ⟨all,h.balance hn hs⟩

theorem rawComputes
    (hn : Y.major n) (hb : ∀ i, (ms i).Backed) (hd : Y.period n ms ≠ 0)
    (hf : (∀ p : Nat.Primes, LinearIndependent ℚ_[p] (fun i => (ms i).z p)) →
      ∃ p, (Y.obj n).Full p)
    (hs : Y.Here S) (B : Basin) :
    (∀ p, (Y.obj n).Full p ∧ LinearIndependent ℚ_[p] (fun i => (ms i).z p)) ∧
    InnerProductSpace.HarmonicAt (P3.Potential.regular (Y.pot B S)) n ∧
    ∀ T, Y.Supports T →
      RawComputes (Y.charge B n) (ratio (Y.pot B S) Y.euler n) ‖(Y.euler.without T).L n‖
        (Y.period n ms) (Y.valuation n ms T) := by
  obtain ⟨h,harm,raw⟩ := Y.rawComputes_bk n ms hn.pos hb (fun i => Y.bk n hn (hb i)) hd
    (fun hi => Y.ready_some n hn (hf hi)) hs B
  refine ⟨fun p => ⟨(Y.ready_iff_full n hn p).mp (h p).1,(h p).2⟩,harm,?_⟩
  intro T ht
  rw [← show Y.bill n ms T = Y.valuation n ms T from
    funext fun p => Y.bill_eq_valuation n ms hn hb ht (h p).1 (h p).2]
  exact raw T ht

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed
