module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStation
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kernel.Port
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConePass
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeCrossing
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Cone.SkyCoord

/-!
# Central ports (V I1)

Conditions use the station's optical geometry in Eulerian coordinates;
at vertices the aligned chart is identity. For inlets we exclude the two
poles as past labels; for outlets as labels of actual crossings.

Interpretations here (and in the rest of the venue geometry) are for
good stations with ready parameters, so in particular there are no
scale channels in the interior.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station

set_option autoImplicit false
@[expose] public section
noncomputable section

open Cyl Kernel

variable {c : Source.Config} (s : Station c)

/-- Closed central tube geometry and FIR channel clearance. -/
structure Lobby (R : ℝ) : Prop where
  pos : 0 < R
  small : R < 0.01
  cone : ConeTube s.G s.H R
  channels : ∃ d > 0, (s.par .inner).Channels ⊤ {x | R < rad x} d

/-- Exceptional generator labels at time zero. -/
def poles : Set (X 3) :=
  {d | d ∈ shell 3 ∧ horFlow .inner (s.G .inner) (s.H .inner) 0 s.L d = d}

/-- Eulerian phase launching a port (at a vertex in the central region). -/
def launch (p : Port) := Sky.phase (s.G .inner) p.1 (ang p.2)

def past (p : Port) := pastLabel s.G s.H p.time (s.launch p)
def cross (p : Port) := hLabel s.G s.H p.time (s.launch p)

/-- Central port for reception. -/
structure Inlet (R : ℝ) (p : Port) : Prop where
  rad : rad p.1 < R
  ne : p.2 ≠ 0
  past : s.past p ∉ s.poles

/-- Central port for emission. -/
structure Outlet (R : ℝ) (p : Port) : Prop where
  rad : rad p.1 < R
  ne : p.2 ≠ 0
  cross : s.cross p ∉ s.poles

/-- Central port with past and crossing labels both nonexceptional. -/
def Ordinary (R : ℝ) (p : Port) := s.Inlet R p ∧ s.Outlet R p

/-- Outgoing leg from one port meets incoming leg to another. -/
def Contact (p q : Port) : Prop :=
  ∃ t, Cone.Meet s.G p.1 q.1 (ang p.2) (ang q.2) t

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station
