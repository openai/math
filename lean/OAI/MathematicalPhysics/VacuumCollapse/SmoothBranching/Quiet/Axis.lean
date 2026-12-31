module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.Defs

/-!
# Radial condition on a quiet cap

Used for choosing closed diamond coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet

set_option autoImplicit false

@[expose] public section
noncomputable section

open Cartan

/-- On a past-shaped cone, require that the vertical axis through its vertex

* lies over the inner disk,
* is timelike at the vertex, and
* serves as a radial center slice-by-slice, in the sense of the strict sign
  of the outgoing radial derivative on the face.

We will not actually need to show that the slices are star-shaped. -/
structure AxisStar (R : ℝ) (c : Cap) (K : Set (V 4)) (v : V 4) : Prop where
  range : rad (sp v) < R
  timelike : bil (c.g v) (tx 1 0) (tx 1 0) < 0
  radial {p} : p ∈ K → p ≠ v → c.Ω p = 0 →
    fderiv ℝ c.Ω p (tx 0 (sp p - sp v)) < 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet
