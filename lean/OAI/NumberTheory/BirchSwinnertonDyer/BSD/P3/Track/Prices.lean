module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Reel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Framem
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.plays.PlayConcrete

/-! Pinned ordinary concrete model: numerical hypotheses for tracking. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P3.Track
open P2 SharedCat

variable (R : Realization) [R.World] {I : Type} [Finite I]

public theorem plays (m : ℕ) [NeZero m] (p : Nat.Primes) (B : AxBlock ℝ (Option I)) :
    Plays p R.b ((R.framem m).mat B) R.ref
      (Real.log m / R.b ^ Nat.card I) (R.apply m (R.paletteMod m B.s)) := by
  exact plays.impl R m p B

end BSD.P3.Track

end OAI.NumberTheory.BirchSwinnertonDyer
