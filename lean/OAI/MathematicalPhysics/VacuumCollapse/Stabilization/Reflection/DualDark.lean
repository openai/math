module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Reflection.DualBridge
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Reflection

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# West tester support refinement

At an illuminated station the sensing region is inside the sheet;
hence outside the sheet a tester obeys a homogeneous local wave
equation. Its support on `ki` is away from the outer boundary.
Finite propagation, using finite causal lifetime from a point with
strict gap, implies vanishing throughout the strict-gap region.
-/

set_option autoImplicit false

public section
open SmoothBranching
open Stabilization.Branching

open SmoothBranching.Ha Stabilization.Branching.Ha Stabilization.Branching.Cal

class DarkAPI [SiteCore] : Prop where
  dark {d : ℕ} {b : West.Beam d} {φ : Farm} {s : Shell} {P r z}
      (h : Supported P b z)
      (hb : b.Valid φ.θ P s.g)
      (hl : b.Lights φ s P)
      (hh : Header φ r s)
      (i x) (hx : sp x ∈ ki) (hp : 0 < s.sheet.gap x) :
    (z i).uncurry x = 0

namespace Supported

export DarkAPI (dark)
end Supported

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Reflection
