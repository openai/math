module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Seat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Stamp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineHubFloor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeLedger

/-!
# The regular pump line

The metric in this chart is in covering space; it is sampled
starting with zero phase.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Screen Lab

variable [Request] [Design] [Block] [Loom]
variable [Vapor] [Loft] [OptNorm] [Tidy] [Cleared]

namespace Cleared

def boat : Boat := Cleared.x.boat

def speed : Speed := boat.actual

def g : LabTen := boat.reg

end Cleared

class StampJoin [Stamp] : Prop where
  eq : Stamp.g = Lab.stamp Cleared.speed.ν Cleared.g 0
  d0 : Stamp.d0 = Cleared.speed.d0
  omega : Stamp.ω = Cleared.speed.Ω

class SeatJoin [Seat] : Prop where
  eq : Seat.t = lapse Cleared.g * K.pi

@[instance_reducible] def makeStamp : Stamp :=
  ⟨Lab.stamp Cleared.speed.ν Cleared.g 0, Cleared.speed.d0, Cleared.speed.Ω⟩

theorem makeStampJoin : letI := makeStamp; StampJoin :=
  letI := makeStamp
  ⟨rfl, rfl, rfl⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.makeStamp SmoothBranching.ADS.Wave.makeStampJoin

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
