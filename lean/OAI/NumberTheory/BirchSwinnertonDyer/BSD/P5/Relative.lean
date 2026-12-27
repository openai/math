module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.RelativeBase
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Endgame.Discrepancy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Supported

/-!
# Elliptic propagation lemma, before Lie descent
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5

open Common P4

/-- Elliptic degree via the relative/one-twist route in V. -/
theorem degree_ec (B : Basin) (E : EC ℚ) : B.degree E.toGS = 0 := by
  exact Endgame.degree_of_goal B (P6.Interpolation.bsd_one E)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5
