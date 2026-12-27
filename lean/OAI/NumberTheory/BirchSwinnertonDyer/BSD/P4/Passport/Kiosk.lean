module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.KioskDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Follow

public section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory BSD.Common
open scoped unitInterval BSD.Common.Analytic

namespace BSD.P4.Passport

open Interp
local notation "Ω" => AlgebraicClosure ℚ

variable {W : Site}

/-- Around any point of an affine site with solvable covering system, there
is a sheet with bridge families available on every safe subset. -/
theorem exists_kiosk [W.U.Aff] (D : System W) {d : ℕ}
    (hD : D.IsSolvableCover d) (x : W.U.pts Ω) :
    ∃ F : Sheet W.U, (∃ y, F.φ.onPts Ω y = x) ∧ ∀ S, Safe S → Nonempty (Kiosk D F S) := by
  exact Follow.kiosk D hD x

end BSD.P4.Passport

end OAI.NumberTheory.BirchSwinnertonDyer
