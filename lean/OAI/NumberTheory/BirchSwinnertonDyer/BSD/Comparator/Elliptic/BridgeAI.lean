module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Elliptic.Elliptic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEulerDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Fresh

/-!
L-series comparison used to state the elliptic algebraic independence
theorem with curves given by Weierstrass equations.
-/

public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 35000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic
open Common Cubic BSDSpec.Elliptic

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

theorem LSeries_eq {s : ℂ} (hs : 3/2 < s.re) :
    E.LSeries s = (ec E).L s := by
  exact (comparison E (ec E).toAV (CategoryTheory.Iso.refl _) s hs).2

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic
