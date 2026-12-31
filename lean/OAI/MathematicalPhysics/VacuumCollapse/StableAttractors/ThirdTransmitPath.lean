module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitLeg
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzFrame

/-!
# Ideal paths (Kit / EBoard.Placement): stages of a leg

Basic geometry in the cylinder, including instantaneous stages of the bend.
In the placement construction the metric `G` here is that of the station.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

section
namespace Leg

variable (l : Leg) (G : X 4 → Mat 4)

/-- Incoming pose at the bend. -/
def before : Ray.Phase 3 := Ray.flow G 0 l.start l.t l.z

/-- Bend event. -/
def event : X 4 := Ray.event l.t (l.before G)

/-- Poses during the turn (including `θ=1` for the outgoing). -/
def sweep (θ : ℝ) : Ray.Phase 3 :=
  ((l.before G).1, X.tail ((G (l.event G)).mv ((l.frame θ).tp 0)))

/-- Ruling momentum (forward orientation). -/
def ruling : X 3 :=
  -X.tail ((G (l.event G)).mv l.pole)

/-- Ideal ray data at any stage of the leg (`Stage`).
Also gives the free rays of the fan. -/
def pose (u θ : ℝ) : Ray.Phase 3 := Ray.flow G 0 l.t u (l.sweep G θ)

/-- Output pose. -/
def out : Ray.Phase 3 := l.pose G l.stop 1

/-- Lorentz transport at the bend itself. -/
def twist (θ : ℝ) : Mat 4 := (l.frame θ).mm l.F.inv

/-- Compatibility of the impact frame. -/
structure Fits : Prop where
  nullFrame : NullFrame (G (l.event G)) l.F
  velocity : l.F.tp 0 = Ray.vel (G (l.event G)) 0 (l.before G).2
  det_pos : 0 < l.F.det

/-- Wellformed ideal leg with strict times and nonzero turn. -/
structure Ok : Prop extends Fits l G where
  lt₁ : l.start < l.t
  lt₂ : l.t < l.stop
  turn_ne : l.turn ≠ 0
  incoming : Ray.Flows G 0 l.start l.t l.z
  outgoing : Ray.Flows G 0 l.t l.stop (l.sweep G 1)

end Leg
end

namespace Wire

variable (w : Wire) (G : X 4 → Mat 4)

def first : Leg := w.leg 0
def last : Leg := w.leg (w.n - 1)

/-- Cut times. -/
def cut (i : ℕ) : ℝ :=
  if i < w.n then (w.leg i).start else w.last.stop

/-- Wire of strict ideal legs, with cuts at fixed times between them.
Pose matching is a separate condition (`Joined`); not expected to hold
as tuning controls vary. -/
structure Ok : Prop where
  pos : 0 < w.n
  ok (i : ℕ) : i < w.n → (w.leg i).Ok G
  stop (i : ℕ) : i < w.n → (w.leg i).stop = w.cut (i+1)

def Joined : Prop :=
  ∀ i, i+1 < w.n → (w.leg i).out G = (w.leg (i+1)).z

end Wire

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
