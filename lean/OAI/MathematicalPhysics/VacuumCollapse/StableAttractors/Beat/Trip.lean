module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Signal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondKernelFields
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondLobby

/-!
# Geometric probes for listening to beat frequencies

In [V] J2, we want a listening arc (`listen`) and two probes (`probe`).
Here is a common set of geometric requirements for probing at a point on an
arc in either mode (forward, adjoint). We orient the arc from the central tube
(lobby, radius R) out into the listening region: pastwards in forward mode,
futurewards in adjoint. The probe launch ports are also in the tube, offset
slightly in time: T lies strictly between launch and interaction. Thus we can
use vacuum and darkness along each probe from interaction back to T without
having to reach its vertex. The past label conditions will allow separating
the rays in the remote tail; the crossing label conditions avoid the source.

Beware the type aliases: `Z` holds spatial momentum (**future** covector);
`Port` holds sky-frame direction and its `q` is a **past** covector, as is
the probe phase gradient.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat

set_option autoImplicit false

open ER Kernel Set
open Source (Config)
open Veil (Pt)
open Cyl (rad)

inductive Mode where
  | forward
  | adjoint
  deriving DecidableEq

/-- Direction from the event to the lobby. -/
def Mode.before : Mode → ℝ → ℝ → Prop
  | .forward, t, u => t < u
  | .adjoint, t, u => u < t

variable {c : Config} (s : Station c)

/-- Inner horizon gap (also Station.airGap). -/
abbrev hgap (x : Pt) := Cyl.gap (s.H .inner) (s.orbit.phi x)

def inside := {x | hgap s x < 0}

def Miss (p : Port) := s.cross p ≠ ang (s.mark.z 0).1

def Pass (R : ℝ) (m : Mode) (z : Z) (T : ℝ) : Prop :=
  m.before z.time T ∧
  Ray.Segment s.glass z.time T z.phase s.clear ∧
  rad (z.atTime s.glass T).1 < R

/-- Incoming directions at events before the lobby. -/
def ForwardSky (R : ℝ) (z : Z) : Prop :=
  ∃ T, Pass s R .forward z T ∧ s.Inlet R ((z.atTime s.glass T).sky s.glass)

/-- Clear for travel to time t in region U. -/
def Z.can (G : Pt → Mat 4) (U : Set Pt) (z : Z) (t : ℝ) :=
  Ray.Segment G z.time t z.phase U

/-- For the adjoint argument, a clear path to an exterior event. -/
def Away (U : Set Pt) (z : Z) : Prop :=
  ∃ t, z.time < t ∧ z.can s.glass U t ∧
    0 < hgap s (z.atTime s.glass t).1

/-- The geometric trip of the listening argument.
`z` is the tested direction, `p i` the launch port for probe i.
All three rays meet at the test event at time `z.time` and
pass through the lobby at time `T`. -/
structure Trip where
  z : Z
  T : ℝ
  p : Bool → Port

namespace Trip

variable (r : Trip)

abbrev event := r.z.1

abbrev time := r.z.time

def listen (t : ℝ) := r.z.atTime s.glass t

def port := (r.listen s r.T).sky s.glass

def probe (i : Bool) (t : ℝ) :=
  let v := r.p i
  Z.ofPhase t (Sky.ride s.glass v.1 v.2 t)

def k (i : Bool) := (r.p i).q s.glass r.time

/-- Times on the tested arc through far time `F` in the adjoint case
(`F` unused in the forward case). -/
def times (r : Trip) (m : Mode) (F : ℝ) : Set ℝ :=
  match m with
  | .forward => Iic r.T
  | .adjoint => Icc r.T F

structure ProbeOK (R : ℝ) (m : Mode) (i : Bool) : Prop where
  shell : (r.p i).2 ∈ StableAttractors.shell 3
  inlet : s.Inlet R (r.p i)
  miss : Miss s (r.p i)
  time : m.before r.T (r.p i).time
  segment : Ray.Segment s.glass (r.p i).time r.time
    (Sky.phase s.glass (r.p i).1 (r.p i).2) s.clear
  meets : (r.probe s i r.time).1 = r.event
  lobby : rad (r.probe s i r.T).1 < R
  apart : s.past (r.p i) ≠ s.past (r.port s)

structure Valid (R : ℝ) (m : Mode) : Prop where
  point : hgap s r.event ≤ 0
  pass : Pass s R m r.z r.T
  inlet : m = .forward → s.Inlet R (r.port s)
  miss : Miss s (r.port s)
  probes : ∀ i, r.ProbeOK s R m i
  distinct : s.past (r.p false) ≠ s.past (r.p true)

/-- Target polarization pair. -/
def Aims (a : Bool → Target) : Prop :=
  ∀ i, (a i).Valid (s.orbit.pull r.event) (r.k s i)

/-- Past the horizon (far endpoint on the adjoint side). -/
def Far (F : ℝ) : Prop :=
  r.time < F ∧ Ray.Segment s.glass r.time F r.z.phase s.clear ∧
  0 < hgap s (r.listen s F).1

/-- Matching phases: beam phases are emission times. This choice will let us
keep using fixed phase germs as we vary the event, by varying the ports along
fixed vertex lines. For Beat we only need the phases along the probe segments
between interaction and T. -/
def Matched (φ : Bool → ScalF) : Prop :=
  ∀ i, ∃ (b : Veil.Beam) (D : Set Pt) (w : ℝ),
    0 < w ∧ b.Good s.glass D w ∧
    Port.onAxis b.a b.o = r.p i ∧ r.time < b.hi ∧ r.T < b.hi ∧ b.phase = φ i

end Trip

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat
