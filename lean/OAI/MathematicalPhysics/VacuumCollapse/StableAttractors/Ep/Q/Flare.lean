module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q.Row
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthQAimDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Del.Long

/-!
# Sessions and the probe wave: definitions

A session consists of launches from the previous and current epoch
(for a triple, the previous is a double with zero payload). Launch commands have a
static payload (`Song`). Positive branch data at launch are specified
using the calibration symbol depending on low inputs. Internal file.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q

set_option autoImplicit false

open PS Packet ER Fifth

def button (y : X 3) : ℝ := Real.smoothTransition (2 - y ⬝ᵥ y)

/-- Session epoch to launch epoch. -/
def emit (prev : Bool) (i : ℤ) : ℤ := if prev then i - 1 else i

/-- Launch epoch to session epoch. -/
def sess (prev : Bool) (i : ℤ) : ℤ := if prev then i + 1 else i

def phys (v : BV) : Pol := fun i => v (.y i)

def yOnly (v : Pol) : BV
  | .y i => v i
  | _ => 0

variable [Epoch]

/-- Which column to sound. -/
def index : Probe → Fin 2
  | .triple .. => 0
  | .edge b _ => if b then 1 else 0

variable [Cur]

def nominal : Glass := printGlass false 0 0

def current (i : ℤ) (f : LF) : Glass := printGlass false i f

/-- Phase uses horizontal Lagrangian data at detection. -/
def route (P : Probe) : Route :=
  let charge := K.val ^ q
  let d := probeRay P probeEnd
  let flow t x := Ray.flow (print0 false) 0 probeEnd t (x, K.val ^ (-q) • d.2)
  { g := nominal
    center := probeRay P
    R t := jac (fun x => (flow t x).1) d.1
    S t := charge • jac (fun x => (flow t x).2) d.1 }

def seed (y : X 3) : ℝ := button (K.val ^ (0.42*q) • y)

/-- Restricting to the flight tube. -/
def clip (y : X 3) : ℝ := button (K.val ^ (0.415*q) • y)

def seedP (P : Probe) (y : X 3) : Pol :=
  seed y • Pi.single (index P) 1

/-- Backward propagation to design previous payload with cancellation. -/
def back (P : Probe) : ZY → BV :=
  (route P).solve nominal 0 (fun y => yOnly (seedP P y))

/-- Launch program, before encoding. -/
def payload (P : Probe) (prev : Bool) : X 3 → Pol :=
  if P.trip then (if prev then 0 else seedP P)
  else if prev then (fun y => phys (back P (-Δ, y)))
  else -seedP P

namespace Route

def modes : Finset (Torus.Z 3) := (Torus.finite_wt (K.val ^ (0.63*q))).toFinset

variable (B : Route) (t : ℝ) (u : X 3 → Pol)

/-- Envelope at launch, restricted to tube. -/
def envelope (x : X 3) : Pol :=
  clip (B.label t x) • osc (-(x ⬝ᵥ (B.center t).2)) • B.out t u x

def note (k : Torus.Z 3) : Note :=
  ((B.center t).2 + Torus.lat k,
   fun i => Torus.fc (Torus.roll (fun x => B.envelope t u x i)) k)

/-- Encode the profile by a song (finite Fourier series). -/
def encode : Song := modes.val.map (B.note t u)

end Route

def song (P : Probe) (prev : Bool) : Song :=
  (route P).encode (timeQ prev) (payload P prev)

/-- Shut off shortly before end of ray window. -/
def exit (P : Probe) (t : ℝ) : ℝ :=
  Real.smoothTransition ((probeStop P - t) * K.val ^ (0.02*q) - 1)

/-- One launch program. -/
def dots (P : Probe) (prev : Bool) : Album :=
  (aimQ P prev).album (song P prev)

/-- Combined album of probes (static). -/
def dotsAll : Album := ∑ a : Probe × Bool, dots a.1 a.2

/-- Output of one launch in a session. -/
def launched (P : Probe) (prev : Bool) (i : ℤ) (f : LF) : X 3 → BV :=
  (route P).T (timeQ prev)
    ((aimQ P prev).branch (f, 0) (emit prev i)) (payload P prev)

/-- Traveling profile from this launch. -/
def wake (P : Probe) (prev : Bool) (i : ℤ) (f : LF) : ZY → BV :=
  (route P).solve (current i f) (timeQ prev) (launched P prev i f)

def mask (P : Probe) (x : X 4) : ℝ :=
  exit P (x 0) * clip ((route P).here x).2

/-- Traveling field (print coordinates). -/
def beam (P : Probe) (i : ℤ) (f : LF) (u : ZY → BV) : TenF :=
  fun x => mask P x • fun j => 2 * ((route P).tensor (current i f) u x j).re

/-- Traveling field (Eulerian). -/
def long (P : Probe) (i : ℤ) (f : LF) (u : ZY → BV) : TenF :=
  pullTen (toPrint false i) (beam P i f u)

def fee : ℝ := Del.fee .Q

/-- Paid long wave. -/
def render (P : Probe) (prev : Bool) (i : ℤ) (f : LF) : TenF :=
  fee • long P i f (wake P prev i f)

/-- Time on the flight. -/
def clock (i : ℤ) (t : ℝ) : ℝ := t - earlyTime i

/-- Both short and long waves of this launch, spliced. -/
def flare (P : Probe) (prev : Bool) (i : ℤ) (f : LF) : TenF :=
  Del.shot (aimQ P prev) .Q (song P prev) (f, 0) (emit prev i) (render P prev i f)

def session (P : Probe) (i : ℤ) (f : LF) : TenF :=
  flare P false i f + flare P true i f

/-- Like `session`, but with just the long waves. -/
def pair (P : Probe) (i : ℤ) (f : LF) : TenF :=
  render P false i f + render P true i f

/-- Keep just the tail of each nominal session (includes all contributions
at its detector). Used as a sharper representative on the bus locus. -/
def tail (P : Probe) (i : ℤ) : TenF :=
  fun x => Real.smoothTransition (clock i (x 0) - probeEnd + 2) • pair P i 0 x

/-- Probe wave (as a function of the low input). -/
def wave (f : LF) : TenF :=
  tile (fun i => ∑ a : Probe × Bool, flare a.1 a.2 (sess a.2 i) f)

def darkWave : TenF := tile (fun i => ∑ P, tail P i)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q
