module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamEvent
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterLabel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdLensInstalled

/-!
# Scene of a cut computation

The view on which we compute in a cell, aperture coordinates,
and the cuts on which traces are read. Compare Beam.2–3. In short:

* Multibeam interaction near a vertex: one common clock and interval;
  each track has its own duct labels.
* Leg: single track, duct clock; at cuts shared with an interaction
  we use that same duct clock in the interaction.
* The view is a union over tracks of thick apertures: duct labels
  below `clearWidth`, clock interval `lo` to `hi` plus collars.
  We use standard margins (`r < 1`) so there is room to move at the
  (smaller) beam width.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Fifth

/-- A cut section across a track, at a fixed duct clock reading.
We identify displacement tensors here with tensors at a nearby
virtual section `ref`, by leading transport. The `vertex` determines
which label convention to use. -/
@[ext] structure RayCut where
  port : Port
  birth : ℤ
  vertex : Vertex
  time : ℝ
  ref : ℝ

variable [Epoch]

/-- Cut offsets from vertex time. -/
def cutWidth : ℋ ℝ := H.val ^ (-0.998 : ℝ)

/-- Width of aperture in physical labels, before the inner collar. -/
def clearWidth : ℋ ℝ := H.val ^ (-0.9994 : ℝ)

section
variable [Cur]

/-- Convert a physical birth label to the label seen at a vertex. -/
def toLocal (p : Port) (v : Vertex) (y : X 3) : X 3 :=
  let Y := H.val • y
  if v = p.birth then Y else
    match v with
    | .print _ => Y
    | .gate _ => (optic.tx p).go Y

/-- From local (trace) label to physical birth label. -/
def fromLocal (p : Port) (v : Vertex) (Y : X 3) : X 3 :=
  H.val⁻¹ •
    (if v = p.birth then Y else
      match v with
      | .print _ => Y
      | .gate _ => (optic.tx p).back Y)

namespace RayCut

variable (s : RayCut)

def tube : Duct := duct s.port s.birth

/-- Eulerian point of a cut. -/
def point (Y : X 3) : X 4 :=
  s.tube.emb (X.cons s.time (fromLocal s.port s.vertex Y))

def label (x : X 4) : X 3 :=
  toLocal s.port s.vertex (s.tube.labels x)

end RayCut

end

namespace Cell

section

variable [Cur] (c : Cell)

def tube (p : Port) : Duct := duct p (c.birthEp p)

def loc : X 4 := event c.vertex c.ep
def clock : X 4 → ℝ := vertexClock c.vertex c.ep
def center : ℝ := vertexTime c.vertex c.ep

def lo : ℝ :=
  if c.leg = none then c.center - cutWidth
  else c.center + cutWidth

open Classical in
def hi : ℝ :=
  match c.leg with
  | none => c.center + cutWidth
  | some p => if c.Exits then (c.tube p).stop
              else (c.next (c.slot p)).center - cutWidth

/-- Actual start, virtual center. -/
def inCut (p : Port) : RayCut :=
  ⟨p, c.birthEp p, c.vertex, c.lo, c.center⟩

open Classical in
/-- On exit use actual cut; otherwise pass at next center (virtual). -/
def outCut (p : Port) : RayCut :=
  let d := c.next (c.slot p)
  if c.Exits then ⟨p, c.birthEp p, c.vertex, c.hi, c.hi⟩
  else ⟨p, c.birthEp p, d.vertex, c.hi, d.center⟩

def Wide (r : ℝ) (y : X 3) : Prop := ‖y‖ ≤ r * clearWidth

def During (r t : ℝ) : Prop :=
  c.lo - r * cutWidth / 4 ≤ t ∧ t ≤ c.hi + r * cutWidth / 4

def Aperture (p : Port) (r : ℝ) (x : X 4) : Prop :=
  let d := c.tube p
  d.emb (d.back x) = x ∧ Wide r (d.labels x) ∧ c.During r (d.time x)

end

variable (c : ℋ Cell)

/-- Work in the interiors of the apertures. -/
def Near (p : ℋ Port) (x : ℋ (X 4)) : Prop :=
  ∃ r : ℝ, r < 1 ∧ Ev (c.Aperture p r x)

/-- Where a cell computation takes place. -/
def view : View K (X 4) :=
  ⟨fun x => ∃ p : ℋ Port, Ev (c.Has p) ∧ Near c p x, fun _ => 1⟩

/-- Remaining-gain weight within a cell. -/
def viewGain : View K (X 4) :=
  (view c).weigh fun x => Real.exp (x 0 - c.hi)

def viewGainSq : View K (X 4) :=
  (view c).weigh fun x => ((viewGain c).w x)^2

/-- Emitter pre-contact region (in interactions):
early along a given track, still clear of the others.
Likewise for a shared-cut collar one can use the cell-view overlap. -/
def EarlyOn (p : ℋ Port) (x : ℋ (X 4)) : Prop :=
  Near c p x ∧
    ∃ ε : ℝ, 0 < ε ∧ Ev (c.clock x ≤ c.center - ε * cutWidth)

end Cell

/-- The whole step view: interaction and each leg. -/
def rootView (v : ℋ Vertex) (ep : ℋ ℤ) : View K (X 4) :=
  ⟨fun x => ∃ c : ℋ Cell, Ev (c.Ok ∧ c.vertex = v ∧ c.ep = ep) ∧ (Cell.view c).has x,
   fun _ => 1⟩

/-- Where (non-low) carriers are allowed. -/
def beamActive (x : ℋ (X 4)) : Prop :=
  ∃ q : ℋ Far.Charge, Ev (q ≠ .lf) ∧ K.Allowed carrier q x

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
