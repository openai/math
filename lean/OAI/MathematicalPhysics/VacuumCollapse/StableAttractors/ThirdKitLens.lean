module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitIndex
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitInstalledWire

/-!
# Knots of the nominal placement

Events at gates and bends. Absolute times in inner chart, with
the integer epoch action (`Lens.shift`, `Knot.shift`). Each lens
is responsible for one ideal bend in the nominal wire.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

namespace Ep

variable [Epoch] [Cur]

/-- Nominal wire (`p` an output port with wire), sending epoch j,
receipt epoch `j + board.shift p`. -/
def wireAt (p : Port) (j : ℤ) : Wire :=
  (wire p).shift (mark j)

end Ep

namespace Kit

open Ep

variable [Epoch] [Cur]

namespace Lens

variable (l : Lens)

def Ok : Prop :=
  board.IsWire l.track ∧ l.index < (wire l.track).n

/-- Leg carrying this bend. -/
def leg : Leg :=
  (wireAt l.track l.epoch).leg l.index

def t : ℝ :=
  l.leg.t

/-- Bend event. -/
def pt : X 4 :=
  l.leg.event stationI

/-- Flight time remaining from bend to arrival at destination gate. -/
def remaining : ℝ :=
  gateTime + mark (l.epoch + board.shift l.track) - l.t

theorem pt_time : l.pt 0 = l.t := rfl

end Lens

namespace Knot

def Ok : Knot → Prop
  | .gate a _ => a ∈ board.gates
  | .bend l => l.Ok

def pt : Knot → X 4
  | .gate a j => gatePt a j
  | .bend l => l.pt

def t (a : Knot) : ℝ :=
  a.pt 0

end Knot

/-- i-th knot of a wire: initial gate, bends, final gate. -/
def knot (p : Port) (j : ℤ) : ℕ → Knot
  | 0 => .gate p.gate j
  | i + 1 =>
    if i < (wire p).n then .bend ⟨p, i, j⟩
    else .gate (board.dst p).gate (j + board.shift p)

end Kit

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
