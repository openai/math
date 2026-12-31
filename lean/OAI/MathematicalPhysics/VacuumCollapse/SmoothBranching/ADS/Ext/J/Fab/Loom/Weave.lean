module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorJFabShop

/-!
# Loom: physical placement with replication

Geometry input for the Tanner seeding mechanism. It allows
assigning charge and pitch data with arithmetic guarantees,
in preparation for the chirp choices.

Experiments in a Latin array are carried by sparsely separated
cells. At an intermediate point in the process they need *identical*
data, in site frames, on certain parts of the hardware. (Namely
probe legs, their bonded partners, and the part of the lock hardware
significant in the local lock expansion.) Also, precise charges have
to be shared on whole grids of experiments for accurate sampling of
chirps.

Here we describe the relevant geometry on a rig.

* There can be designated pairs of waves (or bays) called **copies**.
  This is a partial matching of local diagrams (not necessarily one-to-one).
* The `priority` part includes all bays within the matched diagrams.
  There a special strategy is possible for maintaining the replicated
  data: use a common idealized twist demand, deferring tiny corrections
  until *after* the chirp choices. These corrections include site
  frame shifts, and the effect of the levels chosen.
* Waves with no assigned color are the **fixed** parts of the diagram,
  on which nonpivot charges are assigned in advance (for accurate grid
  data).

The loom input consists of:

* discrete hardware with positions, copies and colors,
* physical artwork (prototype charges and pitches) admitting consistent
  realization at standard part.

See `Weave`, `Art` and the validity predicates below.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Loom

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Zoom]

structure Weave (m : Shop) where
  pos : m.Wave → K
  copy : m.Wave → m.Wave → Prop
  copyBay : m.rig.Bay → m.rig.Bay → Prop
  priority : m.rig.Bay → Bool
  color : m.Wave → Option m.Wave

variable {m : Shop}

def targetLab (m : Shop) [Request] [Design] [Forecast] (s : Stage)
    (i : m.rig.Bay) : Coord :=
  (s.frame.lab (m.target i)).1

namespace Weave

variable (w : Weave m)

/-- Bay center; serves as reference site for this equation. -/
def center (i : m.rig.Bay) : K :=
  w.pos (m.rig.pivot i)

/-- Compatibility with copies. -/
def Repeats {A : Type} (f : m.Wave → A) : Prop :=
  ∀ x y, w.copy x y → f x = f y

def RepeatsBay {A : Type} (f : m.rig.Bay → A) : Prop :=
  ∀ i j, w.copyBay i j → f i = f j

/-- Nearby in bucket coordinates. -/
def Close (_w : Weave m) (x y : m.Wave) : Prop :=
  Price 0 ((m.bucket x).val - (m.bucket y).val)

variable [Request] [Design] [Forecast]

/-- Geometric and copy conditions on a piece of hardware.

* The bay center is the position of its pivot wave. All waves in
  one demand are infinitesimally close to its center.
* Priority bays are more special. We require them to sit exactly
  at one site and have tiny pure-temporal targets.
* Copies are compatible with the wiring: on the bay side, equations
  agree on repeated data; on the wave side, copy tuners must tune
  copy equations.
* A color ties certain choices across copies. Each color must have
  standard finite multiplicity, and its occurrences must be far
  apart.
-/
structure Valid (s : Stage) : Prop where
  pos_lifts : Lifts w.pos
  priority_lifts : Lifts w.priority
  color_lifts : Lifts w.color
  pos_bound (x) : Price (-s.belt) (w.pos x)
  bond (x) : w.pos (m.bond x) = w.pos x
  demand (i x) : x ∈ (m.rig.demand i).support →
    Shadows (w.pos x - w.center i) 0
  close (x y) : Price 0 (w.pos x - w.pos y) → w.Close x y
  target_b (i) :
    Shadows (((targetLab m s i).site (w.center i)).b / s.n) 0
  target_q (i) : Shadows ((targetLab m s i).q / s.n) 0
  point (i x) : w.priority i = true → x ∈ (m.rig.demand i).support →
    w.pos x = w.center i
  tiny (i) : w.priority i = true →
    (targetLab m s i).q = 0 ∧
    Price (s.fy 0.2) (targetLab m s i).b
  symm {x y} : w.copy x y → w.copy y x
  bond_copy {x y} : w.copy x y → w.copy (m.bond x) (m.bond y)
  weight : w.Repeats m.weight
  first : w.Repeats m.first
  color : w.Repeats w.color
  tuner {i k y} : w.copy (m.rig.tuner i k) y →
    ∃ j, w.copyBay i j ∧ y = m.rig.tuner j k
  early : w.RepeatsBay m.rig.early
  target : w.RepeatsBay m.target
  priority {i j} : w.copyBay i j → w.priority i = true ∧ w.priority j = true
  knobs {i j} : w.copyBay i j →
    ∀ k, w.copy (m.rig.tuner i k) (m.rig.tuner j k)
  readout {f : m.Wave → K} : w.Repeats f → w.RepeatsBay (m.rig.readout f)
  multiplicity (c) : Set.Finite { x | w.color x = some c }
  sparse {c x y} : w.color x = some c → w.color y = some c → w.Close x y → x = y

end Weave

/-- Sketches, and an external model at standard part.

`q` and `y` are in site coordinates, with charges normalized by
`s.n`. Not all charge and pitch sketches are used: charges only
on nonpivots, pitches only on *first* nonpivots. The rest have to
be filled in, by momentum conservation and bond setting.
-/
structure Art (m : Shop) where
  q : m.Wave → K
  y : m.Wave → K
  spin : m.Wave → K
  action : m.Wave → K
  Q : m.Wave → ℝ
  Y : m.Wave → ℝ
  I : m.Wave → ℝ

def Free (m : Shop) (x : m.Wave) : Prop :=
  x ∉ Set.range m.rig.pivot

namespace Art

variable (a : Art m)

variable [Request] [Design] [Forecast]

/-- Bounded integral independence on each fixed patch.
`Free` here excludes the pivots from the independence test; we
need the condition on local sets only. -/
def Generic (s : Stage) (w : Weave m) : Prop :=
  ∀ v : Word m.Wave, v.dot a.Q = 0 →
    (∀ x, (v x).natAbs ≤ s.storeCap * (1 + depth s)) →
    (∀ x ∈ v.support, w.color x = none ∧ Free m x) →
    (∀ x ∈ v.support, ∀ y ∈ v.support, w.Close x y) →
    v = 0

/--
An artwork specification.

* Sketches must agree on copies, except action data -- we don't
  require this agreement of the action sketches, which are used
  for choosing energy levels.
* The external model must be momentum-balanced and have strict
  charge ratios for the pole-setting bonds. `t` is an application
  parameter, an upper bound on the size of these ratios. We use the
  margin `t/2` with strict inequality.
-/
structure Valid (s : Stage) (w : Weave m) (t : ℝ) : Prop where
  lifts_q : Lifts a.q
  lifts_y : Lifts a.y
  lifts_spin : Lifts a.spin
  lifts_action : Lifts a.action
  spin (x) : a.spin x = 1 ∨ a.spin x = -1
  spin_bond (x) : a.spin (m.bond x) = a.spin x
  action_bond (x) : a.action (m.bond x) = a.action x
  repeat_q : w.Repeats a.q
  repeat_y : w.Repeats a.y
  repeat_spin : w.Repeats a.spin
  shadow_q (x) : Free m x → Shadows (a.q x) (a.Q x)
  shadow_y (x) : Free m x → m.first x = true → Shadows (a.y x) (a.Y x)
  shadow_action (x) : Shadows (a.action x) (a.I x)
  positive (x) : 0 < a.Q x
  action (x) : 0 < a.I x
  ratio (x) : m.first x = true →
    0 < a.Q (m.bond x) - a.Q x ∧
    a.Q (m.bond x) - a.Q x < (t/2) * a.Q x
  bond (x) : a.Y (m.bond x) = a.Y x
  injective (i) : Function.Injective fun k => a.Y (m.rig.tuner i k)
  balance_q : m.rig.readout a.Q = 0
  balance_b : m.rig.readout (fun x => a.Y x * a.Q x) = 0
  generic : a.Generic s w

end Art

variable [Request] [Design] [Forecast]

/-- Coordinates and initial levels for choosing chirps. -/
structure Draft (m : Shop) where
  x : m.Chart
  level : m.Wave → K

namespace Draft

variable (d : Draft m)

def q (s : Stage) (i : m.Wave) : K := (d.x i).q / s.n
def y (w : Weave m) (i : m.Wave) : K := (d.x i).pitch - w.pos i

/-- Guarantees at the drafting step.

* Replica data exactly equal for charge and pitch.
  Level agreement when input charge and action agree.
* Global agreement with artwork to standard part.
* Finer accuracy on fixed parts.
* Exact momentum balance (which can then recover fine information
  for a pivot via its equation).
-/
structure Valid (s : Stage) (w : Weave m) (a : Art m) : Prop where
  lifts : Lifts d.x
  lifts_level : Lifts d.level
  level (i) : 0 ≤ d.level i ∧ IntK (d.level i)
  positive (i) : 0 < (d.x i).q
  readout (j) : m.rig.readout d.x j = targetLab m s j
  repeat_q : w.Repeats (d.q s)
  repeat_y : w.Repeats (d.y w)
  repeat_level {i k} :
    d.q s i = d.q s k → a.action i = a.action k → d.level i = d.level k
  shadow_q (i) : Shadows (d.q s i) (a.Q i)
  shadow_y (i) : Shadows (d.y w i) (a.Y i)
  exact_q (i) : w.color i = none → Free m i → d.q s i = a.q i
  fine_y (i) : Free m i → m.first i = true →
    Price (s.ny 0.5) (d.y w i - a.y i)
  fine_bond (i) : Price (s.ny 0.5) (d.y w (m.bond i) - d.y w i)
  fine_action (i) :
    Price (s.ny 0.9) ((d.level i + 1/2) / (d.x i).q - a.action i)

/-- Levels including the chirps. -/
def shop (a : Art m) (u : m.Wave → K) : Shop :=
  { m with voice := fun i => (a.spin i, d.level i + u i, 0) }

end Draft

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Loom
