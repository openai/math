module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Chamber.RunnerThreshold
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ride

/-!
# Junction bench

Set up chamber data with a fixed purse for the mission.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc D

variable [Request] [Design] [Forecast] [Zoom]

structure Bench (r : Purse) where
  pJ : K
  len : K
  deploy : X4 → X4
  fold : X4 → X4
  lead : Wind r.active
  ledger : Ledger
  b : Metric
  shh : Metric
  plane : Plane
  drift : Drift
  P : K
  Q : K

namespace Bench

variable {r : Purse} (u : Bench r)

def c : Chamber where
  ann := r.h.ann
  pJ := u.pJ
  len := u.len
  deploy := u.deploy
  fold := u.fold
  y := r.y.year
  z := r.z.year
  dial := r.z.dial
  full := r.active
  silent := r.blank
  lead := u.lead
  ledger := u.ledger
  b := u.b
  shh := u.shh

def s : Stage where
  toParams := r.y.year.junction
  toPlane := u.plane
  toDrift := u.drift
  toClk := r.y.junction r.h.mz
  P := u.P
  Q := u.Q

/-- The rotated tent requirements. -/
def allow : u.c.Allow := fun i =>
  {X | ∀ (a : Sky) (X' : K4), a.turn.pos X' = X → X' ∈ r.tent (still a) i}

end Bench

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
