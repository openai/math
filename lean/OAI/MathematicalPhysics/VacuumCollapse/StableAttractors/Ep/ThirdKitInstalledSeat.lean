module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochCarrier
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBoard
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitSeat
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneRequest -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBusDetAddr -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendOrder -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Mount -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Board -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.ThirdKitTangent

-- internal

/-!
# Nominal seat assignment

Downstream of Fifth.Layout; upstream of nominal wires.
Two epsilon choices:
* racks for all active gates satisfying the geometric desiderata,
  including probe and print requests (even before evaluating at one
  seed, so we can vary it locally);
* seed tangent to all the short-ray encounter tests.

Then `seat` simply evaluates the racks at the seed.
See Rigging for proof.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

-- begin internal

namespace Jig

open Kit Kit.Mount Set

/-- The three controls: seat translation, probe angle, coframe slip. -/
abbrev Knobs := Fin 3 → X 2

/-- A local placement family for one gate, recording control sparsity. -/
structure Rack where
  /-- Distinguished slot (printer, probe, or an auxiliary label). -/
  horn : Label
  center : X 2 → X 4
  aim : X 2 → X 2 → X 3
  mount : X 2 → X 2 → Mat 4
  trim : X 2
  deriving Inhabited

def Rack.x (r : Rack) (u : Knobs) := r.center (u 0)
def Rack.p (r : Rack) (u : Knobs) := r.aim (u 0) (u 1)
def Rack.F (r : Rack) (u : Knobs) := r.mount (u 0) (u 1)

variable [Epoch]

section
variable [Cur]

def Rack.s (r : Rack) (u : Knobs) := r.trim + cluster • u 2

def Rack.ch (r : Rack) (u : Knobs) :=
  chair (r.x u) r.horn (r.F u) (r.s u)

def Beam (a : Addr) := ∃ p, p.gate = a ∧ board.Printing p

def addrMat (c : Seat) (p : Port) (late : Bool) : Mat 3 4 :=
  Tune.printJac stationI gateTime (c.center (optic.label p)) (printTime late) (c.proj (optic.label p))

def axisJac (late : Bool) := jac station.orbit.phi (X.cons (printTime late) Cyl.focus)

structure SetUp (C : ℝ) (a : Addr) (r : Rack) (u : Knobs) : Prop where
  ready : Ready (stationI (r.x u)) (r.p u) (r.F u)
  time : r.x u 0 = gateTime
  near : dist (r.x u) site ≤ cluster
  horn : Slot C r.horn
  size : ‖r.F u‖ ≤ C
  freq : len (r.p u) ∈ Icc C⁻¹ C
  patch : ‖r.s u‖ ≤ 1
  regular {p} : board.Regular p → p.gate = a →
    C⁻¹ ≤ dist r.horn.dir (optic.label p).dir ∧
    dist (dir (r.ch u) (optic.label p)) design.fan ≤ design.gateRadius
  probe : (board.node a).detect →
    r.horn = ghost ∧ dist (unit (r.p u)) design.fan ≤ design.gateRadius ∧
    ∀ q, detAddr q = a → dist (X.tail (r.x u), unit (r.p u)) (probeRequest q) ≤ cluster ^ 3
  printShot {p late} : board.Prints p late → p.gate = a →
    (r.ch u).center (optic.label p) = inkLaunch late (inkOrder p) ∧
    C⁻¹ ≤ |((addrMat (r.ch u) p late).mm (axisJac late)) 0 0|

structure Adjusted (C : ℝ) (a : Addr) (r : Rack) : Prop where
  works {u} : ‖u‖ ≤ 1 → SetUp C a r u
  translation : ¬ Beam a → ∀ u v,
    cluster^4 * dist (u 0) (v 0) ≤ dist (r.x u) (r.x v)
  angle : (board.node a).detect → ∀ u v, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
    cluster^4 * dist (u 1) (v 1) ≤ 2 * dist (unit (r.p u)) (unit (r.p v))

end

def Fits (j : ℋ (Addr → Rack)) :=
  ∃ C : ℝ, 0 < C ∧ Ev (∀ a ∈ board.gates, Adjusted C a (j a))

def racks : ℋ (Addr → Rack) := Classical.epsilon (α := ℋ (Addr → Rack)) Fits

/-- Index ray tips by port (stem) or by gate address (probe). -/
abbrev Tip := Port ⊕ Addr

def gate : Tip → Addr := Sum.elim Port.gate id

section
variable [Cur]

def tag : Tip → Label := Sum.elim optic.label (fun _ => ghost)

def tips : Finset Tip := board.ports.disjSum board.gates

abbrev Row := Option {a // a ∈ board.gates}
abbrev D := Row × Fin 3 × Fin 2
abbrev Seed := D → ℝ

def row (a : Addr) : Row := if h : a ∈ board.gates then some ⟨a, h⟩ else none

def play (z : Seed) (a : Addr) : Knobs := fun k i => z (row a, k, i)

def install (z : Seed) (a : Addr) := (racks a).ch (play z a)

def launch (z : Seed) (r : Tip) :=
  Ray.dir ((install z (gate r)).center (tag r))

def pos (z : Seed) (r : Tip) (t : ℝ) :=
  (Ray.flow stationI 0 gateTime t (launch z r)).1

def tests : Finset (Tip × Tip) := tips ×ˢ tips

/-- Test for ray-ray encounter. Also tests gate separation (take gate time). -/
def test (i : Tip × Tip) (z : Seed) (t : ℝ) := dist (pos z i.1 t) (pos z i.2 t)

end

def Draw (z : ℋ Seed) : Prop :=
  Ev (‖z‖ ≤ 1) ∧ K.Tangent 1 tests test z

def choice : ℋ Seed := Classical.epsilon (α := ℋ Seed) Draw

end Jig

-- end internal

/-- Centers and coframes of gates (epoch 0). -/
public def seat [Epoch] : ℋ (Addr → Kit.Seat) := /-impl-/
  Jig.install Jig.choice

/-- Shortness threshold for legs. -/
public def maxSpan [Epoch] : ℝ := /-impl-/
  if 0 < design.τ then design.τ / 100 else 1

public theorem maxSpan_pos [Epoch] : 0 < maxSpan := /-impl-/ by
  unfold maxSpan
  split
  · exact div_pos ‹_› (by norm_num)
  · exact one_pos

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
