module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Crossing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Timing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Anchor

/-!
# Raw crossings for calibration

The output of the spherical construction and vacuum realization
(Xe, Ae, Io). On each branch one gets a crossing, to arbitrarily
high fixed order, together with an anchored outer deck in reserve.

The order of choices is important. See `Sphere.Timing` for
specialization to the separated parameters.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere

set_option autoImplicit false
@[expose] public section

open Ultra Cal

class RawAPI [SiteCore] : Prop where
  raw (creased : Bool) :
    Timing fun θ k => ∃ φ : Farm, φ.θ = θ ∧ φ.crease = creased ∧
      φ.pinned = true ∧ Crossing k φ ∧ Attach.Anchored φ.zone φ.anchor

theorem exists_raw [SiteCore] [RawAPI] (creased : Bool) :
    Ev (∃ φ : Farm, φ.θ = Param.turf ∧ φ.crease = creased ∧
      φ.pinned = true ∧ Crossing (giant 500) φ ∧ Attach.Anchored φ.zone φ.anchor) :=
  (RawAPI.raw creased).ev

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere
