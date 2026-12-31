module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing.Screen

/-!
# The exterior assembly

The definitions of the fields made with EXLow.

* `song`, `noise` assemble the tape contents in each chart over
  a trial metric. `emit` gives the finished metric (host with waves).
* `deck`: the concrete `Driver`; `pilot`: resulting trial metric.
  `emit pilot` and `mellow pilot` go into the final construction as
  actual and host, respectively.

Choices via `epsilon`; properties proved for usual epochs.
See `Deck` for deployment.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing

set_option autoImplicit false
open scoped Accelerate FastAdditive

open ER Ribbon Screen Cyl

variable [Epoch]

/-! ## Trial tapes -/

local instance : Nonempty Screen := ⟨⟨fun _ => uLoomOn tuned, fun _ _ => default⟩⟩

/-- Chosen family of trial tape solutions. Under `WallDay` they are good. -/
def wall : Screen := Classical.epsilon Good

-- Tape (geometry); its wave/slow fields; tape layout.

abbrev rope (w : Trial) : ℋ (Kit.Lens → Tube) := wall.tape w
abbrev leaf (w : Trial) : ℋ (Kit.Lens → Fields) := wall.fields w
abbrev spanOf : ℋ (Kit.Lens → Span) := fun l => (xAlbum l).s

/-- Untapered wave, in centered master coordinates. -/
def rootWave (w : Trial) : ℋ (Kit.Lens → TenF) :=
  fun l => (rope w l).wave (spanOf l) (leaf w l) 0

/-- Untapered slow residual, in centered master coordinates. -/
def rootNoise (w : Trial) : ℋ (Kit.Lens → TenF) :=
  fun l => (rope w l).push (leaf w l).η

/-! ## Assembly -/

section
variable {F : Type} [Zero F] [MulActionWithZero ℝ F]

-- Assembly with any centered-master inputs. First write in global master
-- (taper is part of that definition). Then read in chart; for tensors
-- also transform the components.

abbrev Stack (F : Type) := Kit.Lens → X 4 → F

open Classical in
def listen [Cur] (w : Trial) (s : Side) (f : Stack F) (y : X 4) : F :=
  if maps s y then xAlbum.write (rope w) f (toMaster s y) else 0

def hearTen [Cur] (w : Trial) (s : Side) (f : Kit.Lens → TenF) : TenF :=
  fun y => inFrame (jac (toMaster s) y) (listen w s f y)

def hearCov [Cur] (w : Trial) (s : Side) (f : Kit.Lens → VecF) : VecF :=
  fun y => (jac (toMaster s) y).tp.mv (listen w s f y)

end

/-- Wave payload of the trial, in both charts. -/
def song (w : Trial) : ℋ Duo := fun s => hearTen w s (rootWave w)

/-- Slow residual payload of the trial. -/
def noise (w : Trial) : ℋ Duo := fun s => hearTen w s (rootNoise w)

/-- Inlet shutter on inner side. -/
def curtain [Cur] : Side → ScalF
  | .inner => fun y => Case.rise (startX .inner y - 0.125)
  | .outer => 1

/-- Raw compatible addition, with inlet shutter (that's separate
from tape tapering, already in `song`). -/
def payload (w : Trial) : ℋ Duo :=
  fun s y => curtain s y • song w s y

/-- Finished emission. -/
def emit (w : Trial) : ℋ Duo :=
  glazed sealMap (w.g + payload w)

/-! ## Driver -/

/-- Inverse metric tested against the mixed clock. -/
def byMix (s : Side) (g : TenF) (y : X 4) : ℝ :=
  Mat.bil (unpack (invTen (g y))) (mix s y) (mix s y)

/-- Tested instead against coordinate time. -/
def byWall (g : TenF) (y : X 4) : ℝ :=
  unpack (invTen (g y)) 0 0

def ratio (s : Side) (g : TenF) : ScalF := fun y => byWall g y / byMix s g y

/-- Factor: convert acceleration-normalized on the actual metric to
mixed-clock normalization, then scale back as with the raw host. -/
def factor (w : Trial) : ℋ (Side → ScalF) := fun s y =>
  (ratio s (w.g s) y)⁻¹ * ratio s (emit w s) y

def deck : Driver where
  origin := rootPair
  emit := emit
  factor := factor
  pad := rimDelta

def pilot : Trial := Classical.epsilon deck.Winner

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing
