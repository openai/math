module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.ScreenAim
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTunePrint
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flow
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.ScreenPolarizationAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendTilt -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentBase

-- internal

/-!
# Spot ray center and split parameters

`Ep.trial*`: rays from slice in nominal print geometry.
`Aim.center`: event at spot time on the central ray.
`Aim.xy`: calibrated split coordinates for this spot. The boxes for this
choice depend only on hardware, not the ray.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section
noncomputable section

namespace Ep
@[expose] section

variable [Epoch] [Cur]

def trialRay (late : Bool) (z : Ray.Phase 3) (t : ℝ) : Ray.Phase 3 :=
  Ray.flow (print0 late) 0 0 t z

def trialEvent (late : Bool) (z : Ray.Phase 3) (t : ℝ) : X 4 :=
  Ray.event t (trialRay late z t)

def trialCov (late : Bool) (z : Ray.Phase 3) (t : ℝ) : X 4 :=
  Ray.cov (print0 late (trialEvent late z t)) 0 (trialRay late z t).2

end
end Ep

namespace Fifth.Aim

private def chosenTiles [Epoch] [Cur] (loom : Fin 3 → Loom) : Fin 3 → X 2 × ℝ := /-impl-/
  Trio.select (fun i => Ep.baseTrio (loom i)) (Ep.printGlass (loom 0).sender 0 0)
    (0, X.cons (-1) 0) (fun i => (Ep.tiltXY (loom i), Ep.tiltRadius))

/-- Centers of the selected split subboxes. -/
def offset [Epoch] [Cur] (loom : Fin 3 → Loom) : Fin 3 → X 2 :=
  fun i => (chosenTiles loom i).1

/-- Common radius of the selected split subboxes. -/
def radius [Epoch] [Cur] (loom : Fin 3 → Loom) : ℝ :=
  (chosenTiles loom 0).2

@[expose] section

def origin (a : Aim) : Ray.Phase 3 :=
  (a.z, a.w)

variable [Epoch] [Cur]

def xy (a : Aim) (j : Fin 3) : X 2 :=
  offset a.loom j + radius a.loom • a.uv j

def time (a : Aim) (j : Fin 3) : ℝ :=
  Ep.K.val ^ (-Ep.l) * a.u j

def center (a : Aim) (j : Fin 3) : X 4 :=
  Ep.trialEvent a.tint.sender a.origin (a.time j)

end
end Fifth.Aim

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
