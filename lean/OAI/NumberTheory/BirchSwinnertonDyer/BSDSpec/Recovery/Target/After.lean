module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.P5RecoveryTarget
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Beacon

/-!
# Support after nonvanishing

Companion lemmas to `Target`, after the nonvanishing theorem.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Target

open BSD.Sonar

variable (T : Target)

theorem left (z : ℂ) (h : z ∈ T.poles) : z.re ≤ 0 := by
  rw [poles, T.spectrum.support] at h
  exact (BSD.Sonar.beacon T.av T.euler T.marks_D).left z h

theorem beacon : Beacon (↑) T.pitch T.m where
  toRadio := T.radio
  left z h := T.left z (by rw [poles, T.spectrum.support]; exact h)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Target
