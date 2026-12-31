module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitCast
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitInk
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPieces

/-!
# Nominal routing conventions

Each track is identified by an output port and sending epoch;
see Fifth.Board and Fifth.Pieces. Here we trace their ideal paths.

* `Link`: a flight forming one edge of the wire polygon.
  (Unlike `Leg`, cut at bends.) See `Link.Join` in Atlas:
  between knots `src`, `dst` with casts `left`, `right` there;
  `start`, `stop` carry full (not normalized) momentum.
* `OnTrack`: an occurrence of a cast point as part of a beam track
  or buffers around it.
* `Visits`: the expected incidences, at gate and print vertices.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit

set_option autoImplicit false

open Ep Ray

/-- Polygonal link, numbered from 0 (gate to first pin). -/
@[ext] structure Link where
  track : Port
  index : ℕ
  epoch : ℤ
deriving Inhabited, DecidableEq

variable [Epoch] [Cur]

/-- Nominal phase at gate, with full momentum. -/
def fullZ (p : Port) : Phase 3 :=
  (seat p.gate).center (optic.label p)

namespace Link
variable (r : Link)

def Ok : Prop :=
  board.IsWire r.track ∧ r.index ≤ (wire r.track).n

def leftLens : Lens :=
  ⟨r.track, r.index - 1, r.epoch⟩

def rightLens : Lens :=
  ⟨r.track, r.index, r.epoch⟩

def src : Knot := knot r.track r.epoch r.index
def dst : Knot := knot r.track r.epoch (r.index + 1)

def left : Cast :=
  if r.index = 0 then .stem r.track r.epoch
  else .fan r.leftLens 1

def right : Cast :=
  if r.index < (wire r.track).n then .fan r.rightLens 0
  else .stem (board.dst r.track) (r.epoch + board.shift r.track)

def start : Phase 3 :=
  if r.index = 0 then fullZ r.track else r.leftLens.leg.sweep stationI 1

def stop : Phase 3 :=
  if r.index < (wire r.track).n then r.rightLens.leg.sweep stationI 0
  else fullZ (board.dst r.track)

end Link

/-- Track occurrence of a cast: one of
* launching stem or (wire case) arrival stem, with full test domain `Has`,
  even extending through the adjacent pin on a wire (first / last bend respectively);
* a leg stage in the wire, allowing full fan sweep at exact bend instant.
-/
inductive OnTrack (p : Port) (i : ℤ) : Cast → ℝ → Prop
  | launch {t : ℝ} : board.HasOut p → (Cast.stem p i).Has t → OnTrack p i (.stem p i) t
  | arrive {t : ℝ} : board.IsWire p →
      (Cast.stem (board.dst p) (i + board.shift p)).Has t →
      OnTrack p i (.stem (board.dst p) (i + board.shift p)) t
  | bend {t θ : ℝ} {l : Lens} : l.Ok → l.track = p → l.epoch = i →
      l.leg.Stage t θ → OnTrack p i (.fan l θ) t

/-- Vertex incidences of the track, including epoch. -/
def Visits (p : Port) (i : ℤ) (v : Vertex) (j : ℤ) : Prop :=
  board.AtVertex v p ∧ (if v = p.birth then j else j - board.shift p) = i

/-- Gate or print vertex event. -/
def nominal (v : Vertex) (j : ℤ) : X 4 :=
  match v with
  | .gate a => gatePt a j
  | .print late => printAxis late + X.cons (mark j) 0

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit
