module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Alg.PerImpl
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Per
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Per

/-! Accessor for the implementation of algebraic periods. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Alg

variable {R : Type} [CommRing R]

private theorem period_actual (r : R →+* ℂ) : period r = Actual.period r := by
  rfl

theorem period_eq (r : R →+* ℂ) :
    period r = (Sm.period.pre (stage r)).comp (toSmooth r).route :=
  (period_actual r).trans (Actual.period_eq r)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Alg
