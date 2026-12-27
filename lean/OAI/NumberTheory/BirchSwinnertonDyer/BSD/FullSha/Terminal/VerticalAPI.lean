module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Terminal.Spec
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Good
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DetectionDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Terminal.Impl

/-! # Vertical strand theorem -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.SharedCat BSD.P2 BSD.P2.H

namespace BSD.FullSha.Terminal

variable {A : Arith} {V : A.C} {K : Level} {p : Nat.Primes}

/-- Given clear charges along pins and a temperature, produce
a vertical Series (with corresponding `spend` flag). -/
theorem exists_vertical (T : Tape A) [Shifts A] [H.Good A] [T.Good] [T.Detection]
    [Neutral V] (Q : Pins K p → SimpleScore (Cut V))
    (hc : ∀ v, (Q v).Clear) {L η ε z : ℝ} (hL : 0 ≤ L)
    (hlo : ∀ v, SimpleScore.const (-L) ≤ Q v) (hhi : ∀ v, Q v ≤ 0)
    (hη : 0 < η) (hε : η ≤ ε) (hz : 0 < z) :
    ∃ D : Series T V, D.z = z ∧ Vertical Q L η ε D := by
  exact exists_vertical_impl T Q hc hL hlo hhi hη hε hz

end BSD.FullSha.Terminal

end OAI.NumberTheory.BirchSwinnertonDyer
