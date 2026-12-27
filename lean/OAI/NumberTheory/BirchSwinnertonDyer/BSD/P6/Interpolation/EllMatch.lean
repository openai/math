module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Volume
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Earn.Profit


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation

open Common P4 P5 Real MeasureTheory SampleSeed

variable (B : Basin)

lemma realize {E : EC ℚ} {S : Finset Nat.Primes} {U : EC.Office S}
    {t : E.Earn B S U} (m : t.Match) :
    Realizes ((ell E).pot B S) E.euler.L (1/2) := by
  rw [show (1:ℝ)/2 = (ell E).exponent + 1 by norm_num [exponent]]
  exact m.1

open Relative in
/-- The restored half-potential agrees with the log modulus of the
entire continuation. -/
theorem individual (hd : B.degree (GS.Gm ℚ) = 0) (E : EC ℚ) (hp : E.HasPeer)
    {S : Finset Nat.Primes} (hs : Guarded S) (he : Entry S E.toGS.primary) :
    R B E S =ᵐ[volume] fun z => log ‖E.entireL (1+z)‖ := by
  rw [surface B E hs he]
  apply EC.Earn.one B ⟨hs,(entry_ell _ _).mp he⟩ hp
  exact fun _ t => ae_entire B E (realize B (t.absolute hd))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation
