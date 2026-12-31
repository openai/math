module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.Backdrop
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.KerrHorizonAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.ArrivalDefs

/-!
# Contact transfer lemma

Optical input for a crease persisting to concealment (Paper VI, contact
analysis). Use the late cylinder with its auxiliary horizon.
If the visible portion of the edge is nonempty but concentrated close to
one point of the horizon (near the equator), there is an internal gap in
the active slopes somewhere on the arrival front.

Closeness can depend upon a lower bound on spin: here `ε` is a lower
bound on the backdrop error *parameter*, which implies such a bound on
sufficiently good spinning backdrops.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Transfer

set_option autoImplicit false
public section

open SmoothBranching
open Kerr

class API : Prop where
  contact :
    ∃ D ∈ Backdrop.spinning,
      ∀ ε : ℝ, 0 < ε → ∃ r > 0, ∀ d ∈ D, ε ≤ d.ε →
        ∀ (f : V 3 → ℝ), d.cyl.Edge 6 f →
          (∃ m, rad m = 1 ∧ f m < d.h (0, m)) →
          ∀ n, rad n = 1 → |dir (Model.spin d.p) ⬝ᵥ n| ≤ 1/8 →
            (∀ m, rad m = 1 → f m < d.h (0, m) →
              dist m n + (d.h (0, m) - f m) < r) →
            d.cyl.Gap (d.cyl.cap f)

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Transfer
