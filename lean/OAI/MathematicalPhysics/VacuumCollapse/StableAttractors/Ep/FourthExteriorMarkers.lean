module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthExteriorGeometry

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRimsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EX.FourthExteriorCorridor -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic

-- internal

/-!
# Exterior marker API

See Geometry for field names; proof in Corridor.
See also Match for comparing with the horizon certificate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open scoped Tactic.Generic

/-- Marker geometry package. -/
public theorem markersX : Usually MarkersX := /-impl-/ by
  generic e =>
    exact EX.illumination (demand% EX.reference) (demand% rims)

open Cyl

/-- Ordinary low-order control for tilting. For inner this is stated
on the overlap near the end, not elsewhere. -/
public theorem postX_ord : Usually (
    ∀ (s : Side) (x : ℋ (X 4)), (s = .inner → Ev (rad x ∈ Set.Icc 0.9 0.99)) →
      ordinary.Sym ((Ep.preM / 2 : ℕ) : ℕ∞) (postX s) x (fun _ => 1) 1) := /-impl-/ by
  generic e =>
    exact EX.post_ord (demand% EX.reference) (demand% rims)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
