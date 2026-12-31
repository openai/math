module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAxis

/-!
# Sky coordinates for a central line

Namespace `Cyl.Cone`. Rays directed by `d` on the unit sphere as
in `Sky`. On each leg `l` use coordinates:

* `u`: vertex time;
* `d`: sky label at vertex;
* `t`: endpoint slice time.

The first two coordinates are valid on `l.region` except that the
second is invalid at the vertex. At the rim we define them by a
nearest-root selector; the local inverse identities will even hold
in neighborhoods in ambient spacetime (not just one-sided).

Most of the API uses the ambient sphere representation. We also
define the maps in stereographic coordinates, using a Boolean chart
selector and grouping coordinates in `X 4` time first, then vertex
time, then sky chart coordinates.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Cone

set_option autoImplicit false

open Set Ray

def vertex (a : ℝ → X 3) (u : ℝ) : X 4 :=
  X.cons u (a u)

variable (g : Pair) (l : Leg) (a : ℝ → X 3)

def start (u : ℝ) (d : X 3) : Phase 3 :=
  Sky.phase (g .inner) (vertex a u) d

def ride (u : ℝ) (d : X 3) (t : ℝ) : Phase 3 :=
  through g l.side u t (start g a u d)

def hit (u : ℝ) (d : X 3) (t : ℝ) : X 4 :=
  event t (ride g l a u d t)

def times (u : ℝ) (d : X 3) : Set ℝ :=
  l.times g u (start g a u d)

/-- Relation whose functional inverse gives the first two coordinates. -/
def Shot (u : ℝ) (d : X 3) (x : X 4) : Prop :=
  d ∈ shell 3 ∧ x 0 ∈ times g l a u d ∧ hit g l a u d (x 0) = x

def nearest (anchor : ℝ × X 3) (P : ℝ × X 3 → Prop) : ℝ × X 3 :=
  Classical.epsilon (fun p => P p ∧ ∀ q, P q → dist anchor p ≤ dist anchor q)

def decode (x : X 4) : ℝ × X 3 :=
  let foot := X.cons (x 0) ((max 1 (rad x))⁻¹ • X.tail x)
  let anchor := Classical.epsilon (fun p : ℝ × X 3 => Shot g l a p.1 p.2 foot)
  nearest anchor (fun p => p.2 ∈ shell 3 ∧ hit g l a p.1 p.2 (x 0) = x)

/-- Emission time of the cone through x. -/
def emit (x : X 4) : ℝ := (decode g l a x).1

/-- Sky label of the generator through x. -/
def sky (x : X 4) : X 3 := (decode g l a x).2

/-- Coordinate functions (on patch b). -/
def coord (b : Bool) (x : X 4) : X 4 :=
  X.cons (x 0) (X.cons (emit g l a x) (stereo b (sky g l a x)))

/-- Coordinate parametrization of spacetime. -/
def param (b : Bool) (y : X 4) : X 4 :=
  hit g l a (y 1) (unstereo b (X.tail (X.tail y))) (y 0)

/-- A contact between the future cone from e and the past cone from f.
For chronological vertex pairs these given durations will be nonzero. -/
def Meet (e f : X 4) (d d' : X 3) (t : ℝ) : Prop :=
  d ∈ shell 3 ∧ d' ∈ shell 3 ∧
  t ∈ Leg.future.times g (e 0) (Sky.phase (g .inner) e d) ∧
  t ≤ f 0 ∧ Sky.hit (g .inner) e d t = Sky.hit (g .inner) f d' t

def meeting (e f : X 4) (d : X 3) : ℝ × X 3 :=
  Classical.epsilon (fun p => Meet g e f (ang d) p.2 p.1)

/-- Map from e's sky to f's sky through the contact. -/
def contact (e f : X 4) (d : X 3) : X 3 := (meeting g e f d).2

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Cone
