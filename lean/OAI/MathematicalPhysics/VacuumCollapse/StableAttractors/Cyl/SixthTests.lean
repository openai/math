module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthChron
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoWitnessDefs

/-!
# Tests on curvature and visibility

Here g denotes a rescaled metric pair; p is intended for the
physical metric in the interior. "Send" as in `Chron`: strictly
timelike chains, on the full cylinders. These are geometry tests
on models; further arguments go into showing visibility on actual
developments.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

/-- Every event on inner horizon H can send to a whole cut of C.
Every interior event can send to some C point. -/
structure Reach (g : Pair) (H C : Horizon) : Prop where
  cut : ∀ x, gap H x = 0 → ∃ t : ℝ, ∀ y : X 4, y 0 = t → gap C y = 0 → Send g x y
  some : ∀ x ∈ tube 1, ∃ y, gap C y = 0 ∧ Send g x y

/-- Sign-changing curvature + determinant test along marked events. -/
structure Signs (p : GField) (x : ℝ → X 4) : Prop where
  pos : ∃ t, 0 < kretsch p (x t)
  neg : ∃ t, kretsch p (x t) < 0
  witness : ∃ t, HasWitness p (x t)

/-- Tests for local attraction. In particular we require every
marked event to be able to send to a whole cut of the exterior
horizon, and a nonzero curvature point in the interior cylinder
to send to *every* point of a later interior slice. -/
structure Tests (g : Pair) (p : GField) (x : ℝ → X 4) (C : Horizon) : Prop
    extends Signs p x where
  cut : ∀ s, ∃ t : ℝ, ∀ y : X 4, y 0 = t → gap C y = 0 → Send g (x s) y
  some : ∀ x ∈ tube 1, ∃ y, gap C y = 0 ∧ Send g x y
  slice : ∃ x : X 4, ∃ t : ℝ, kretsch p x ≠ 0 ∧ rad x < 1 ∧
    ∀ y ∈ tube 1, y 0 = t → Ch (g .inner) x y

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
