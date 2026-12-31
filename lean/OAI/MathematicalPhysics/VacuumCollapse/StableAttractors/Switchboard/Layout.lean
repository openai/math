module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Switchboard.ControllerNet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondLineup
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondKernelRank
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationGood
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthChron

/-!
# Standing scalar controller layouts

Nodes (taps) at central events. We use *layouts* with receivers and
senders disjoint and free wiring from the former to the latter (ideal
stage); *relays* also allowing a third node and tuning angular
directions for transmission between them (link stage); and finally
*local* plans with every node both receiving and sending, using
purely instantaneous and local wiring (device stage).

Design steps: `Full` → `Ideal` → `Edges` → `Ladder` →
`Relay` → `LocalPlan` → add `Paint`. The `Ready` and `Rank` imports are
for the setting of the design theorems (size and PBH hypotheses).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Switchboard

set_option autoImplicit false
set_option synthInstance.maxSize 512
@[expose] public section
noncomputable section

open scoped Accelerate FastAdditive
open Set Filter Topology
open Cyl Kernel

/-- A tap is an angular test (cross Hessian) at a port. -/
abbrev Tap := X 4 × Detector

variable {c : Source.Config} {I J : Type}

namespace Tap

variable (p : Tap)

def atDir (d : X 3) : Port := (p.1, d)
def port := p.atDir p.2.d
abbrev time := p.1 0

def shift (u : ℝ) (p : Tap) : Tap := (p.1 + X.cons u 0, p.2)

/-- Angular test. -/
def onPort {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Port → E) : E :=
  p.2.test (f ∘ p.atDir)

def axis (s : Station c) : Axis := Axis.atPoint s.glass p.1

def center := X.cons p.time p.2.d

end Tap

variable (s : Station c)

-- Instance shortcuts to speed up the concrete-state calculations.

scoped instance (priority := 2000) : NormedAddCommGroup s.U := inferInstance
scoped instance (priority := 2000) : NormedSpace ℝ s.U := inferInstance

structure Base (R : ℝ) : Prop where
  good : s.Good
  enhanced : s.Enhanced
  controlled : s.Controlled
  lobby : s.Lobby R

/-- Comparing two events. -/
abbrev Before := Ch (s.G .inner)

def Comparable (x y : X 4) := Before s x y ∨ Before s y x

/-- Eligibility of one node. Keep spacelike clock seam clear through
the end of the emission (the room is for all directions because the
contact construction will have to change direction). -/
structure Placed (R : ℝ) (p : Tap) : Prop where
  good : p.2.Good
  ordinary : s.Ordinary R p.port
  start : Before s 0 p.1
  stop : Before s p.1 (X.cons s.L 0)
  room : ∀ d ∈ shell 3, s.reach (p.atDir d) < s.L

/-- Node locations on a timeline, distinct. -/
structure Row (R : ℝ) (p : I → Tap) : Prop where
  placed (i) : Placed s R (p i)
  distinct {i j} : i ≠ j → Comparable s (p i).1 (p j).1

/-- A regular kernel pair (receiver first). If `skip`, ignore lag
zero; at positive lag the comparison will already hold by
single-node placement. -/
structure Clean (skip : Prop) (p q : Tap) : Prop where
  compare : ¬ skip → Comparable s p.1 q.1
  clear : ¬ skip → ¬ s.Contact q.port p.port
  later : ∀ n : ℕ, 0 < n → ¬ s.Contact q.port (p.port.shift (n*s.L))

def message (lag : ℕ) (p q : Port) : ℝ :=
  if lag = 0 then s.K q p else s.diffuse q (p.shift (lag*s.L))

def radio (lag : ℕ) (p q : Tap) : ℝ :=
  p.onPort (fun x => q.onPort (message s lag x))

def noSkip (_ : I) (_ : J) : Prop := False

def relayed (skip : Prop) (lag : ℕ) (p q : Tap) : ℝ := by
  classical
  exact if lag = 0 ∧ skip then 0 else radio s lag p q

/-- Kernel net, omitting zero-lag terms marked `skip`. -/
def panel [Fintype I] [Fintype J] (skip : I → J → Prop)
    (p : I → Tap) (q : J → Tap) : Net s.U I J where
  clock := s.orbit.act
  send := cols (fun j => (q j).onPort s.B)
  hear := ContinuousLinearMap.pi (fun i => (p i).onPort s.C)
  transfer lag := cols (fun j i => relayed s (skip i j) lag (p i) (q j))

/-! ### Ideal layouts -/

/-- Taps `p` (receivers) then `q` (senders) as arguments, as in
`panel`, `radio`, `message` (note the station kernels take the
*other* order). Geometry: all taps chronologically comparable;
no forward contacts from senders to receivers. -/
structure Layout (R : ℝ) (p : I → Tap) (q : J → Tap) : Prop where
  receivers : Row s R p
  senders : Row s R q
  clean (i j) : Clean s False (p i) (q j)

/-- Initial rack with read and write rank. -/
structure Full (R : ℝ) [Fintype I] [Fintype J] (p : I → Tap) (q : J → Tap) :
    Prop extends Layout s R p q where
  early (i j) : (p i).time < (q j).time
  mono : Function.Injective (panel s noSkip p q).hear
  onto : Function.Surjective (panel s noSkip p q).send

/-- Successful wiring, possibly nonlocal. -/
structure Ideal (R : ℝ) [Fintype I] [Fintype J]
    (p : I → Tap) (q : J → Tap) (F : Wiring I J) :
    Prop extends Layout s R p q where
  forward (i j) : F (unit i) j ≠ 0 → (p i).time < (q j).time
  success : (panel s noSkip p q).Success F

/-- As `Ideal`, with separate endpoints for each wire. Weight `g i`
wires from receiver `p i` to sender `q i`. -/
structure Edges (R : ℝ) [Fintype I] (p q : I → Tap) (g : I → ℝ) :
    Prop extends Layout s R p q where
  early (i) : (p i).time < (q i).time
  success : (panel s noSkip p q).Success (diagonal g)

/-! ### Relay triples -/

/-- Node index on an array of edges. -/
abbrev Pin (I : Type) := I × Fin 3

/-- Receiver `x` follows sender `y` immediately in a triple. -/
def link (x y : Pin I) : Prop := x.1 = y.1 ∧ x.2.val = y.2.val + 1

def mute (x y : Pin I) : Prop := x = y ∨ link x y

structure Triple (a b c : Tap) : Prop where
  first : Before s a.1 b.1
  second : Before s b.1 c.1
  ab : s.Contact a.port b.port
  bc : s.Contact b.port c.port
  ac : ¬ s.Contact a.port c.port

/-- Two contacts per edge (a triple), with edge-design success
between the two ends. -/
structure Ladder (R : ℝ) [Fintype I] (p : Pin I → Tap) (g : I → ℝ) : Prop where
  row : Row s R p
  edges : Edges s R (fun i => p (i, 0)) (fun i => p (i, 2)) g
  triple (i) : Triple s (p (i, 0)) (p (i, 1)) (p (i, 2))

/-- Plus avoidance of all undesired contacts. -/
structure Relay (R : ℝ) [Fintype I] (p : Pin I → Tap) (g : I → ℝ) :
    Prop extends Ladder s R p g where
  clean (x y) : Clean s (mute x y) (p x) (p y)

/-! ### Local layouts -/

abbrev Patch := X 4 × X 4 → ℝ

/-- Causal-side self kernel extension (receiver first). -/
def Fills (p : Tap) (h : Patch) : Prop :=
  ∀ᶠ z in 𝓝 (p.center, p.center), CAt ⊤ h z ∧
    (z.2 0 < z.1 0 →
      h z = s.K (.onAxis (p.axis s) z.2) (.onAxis (p.axis s) z.1))

/-- Test the self kernel to get self coefficient k. -/
def pilot (p : Tap) (h : Patch) : ℝ :=
  p.2.test fun d => p.2.test fun e => h (X.cons p.time d, X.cons p.time e)

/-- Local wiring (`g` now denotes *strength*); skips only the
self interaction, which is instead incorporated in the wiring. -/
structure LocalPlan (R : ℝ) [Fintype I]
    (p : I → Tap) (h : I → Patch) (g : I → ℝ) : Prop where
  row : Row s R p
  clean (i j) : Clean s (i = j) (p i) (p j)
  fills (i) : Fills s (p i) (h i)
  sign (i) : g i < 0
  success : (panel s Eq p p).Success
    (diagonal (fun i => gain (pilot (p i) (h i)) (g i)))

/-- Different nodes have distinct asymptotic generator labels,
including after shifting by any number of periods. -/
def Paint (p : I → Tap) : Prop :=
  ∀ i j, i ≠ j → ∀ n : ℤ, s.past (p i).port ≠ s.past ((p j).port.shift (n*s.L))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Switchboard
