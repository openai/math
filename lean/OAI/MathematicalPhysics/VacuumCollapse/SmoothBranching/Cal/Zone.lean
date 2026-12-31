module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalMetric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabTurf

/-!
# Environment for access
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal

set_option autoImplicit false
@[expose] public section
noncomputable section

/-- Environment. The crease case pertains to Theorem C. `K` is the spatial cage
used to localize pin alternatives in the expanding chamber (whole annulus in
the crease case). -/
structure Zone where
  θ : Turf
  crease : Bool
  K : Set (V 3)
  /-- Also track a pin, tuning the station to a tangency during calibration.
  If `false` we use a variant of the smooth-horizon branch: we stay in
  strict geometry (without imposing north–south dynamics), with `K`
  empty and no pin dial. -/
  pinned : Bool := true
  /-- Optional further objective on strict E geometry in the unpinned case.
  Takes the E metric and the period. Subject to stability requirements;
  carried during calibration but not required along walks. -/
  objective : (V 4 → Mat 4 4) → ℝ → Prop := fun _ _ => True
  deriving Inhabited

/-- Data at a point along a strict access route (Xa1, Ae).
 `g` is the physical Cartesian metric on X. `y` marks the guide, by a single
 seam point; not used outside the crease case. The period is external. -/
structure Root where
  g : Cyl.Fabric
  y : V 3
  deriving Inhabited

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal
