module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Survey
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Coef.Signal

/-!
# From a log survey to interpolation & length application
-/

set_option autoImplicit false

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur
open Common

theorem Survey.challenge {E : EC ℚ} {p : Nat.Primes} {W : WeierstrassCurve ℤ}
    (s : Survey E W p) :
    Challenge s.r.F s.logPoints s.t := by
  exact Coef.complete s

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur
