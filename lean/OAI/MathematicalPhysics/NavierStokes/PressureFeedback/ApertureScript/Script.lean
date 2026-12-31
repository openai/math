module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ApertureScript.Pattern
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.World
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Orr.ColumnSchedule


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ApertureScript

open Analysis.AsymptoticField Set
open scoped FastCol

/-- Slot roles. Each island has a clock and a probe;
if clearances are present, also one and two. -/
inductive Cue where
  | one | two | clock | probe
  deriving DecidableEq

@[simp] def Cue.Use (rinse : Bool) : Cue → Prop
  | .one | .two => rinse
  | .clock | .probe => True

variable [Scale]

/-- Address on an aperture. For `probe`, the fields
are lane, beat number and slope index, respectively. -/
inductive Tag (n : ℕ) where
  | one | two
  | clock (i : Fin n)
  | probe (i : Fin n) (b j : 𝓡)

@[simp] def Tag.cue {n : ℕ} : Tag n → Cue
  | .one => .one
  | .two => .two
  | .clock .. => .clock
  | .probe .. => .probe

open Orr

/-- A lane. Its nested room cutoffs; clock menu; and slope envelope.
These data do not depend on angles. -/
structure Lane where
  room : ℕ → AsymptoticVector3 → 𝓡
  /-- beats 0 through top. -/
  top : 𝓡
  rate : 𝓡 → AsymptoticVector3 → 𝓡
  /-- Center and (signed) halfwidth of aperture in slope.
    May depend on beat and label in Q to target a narrower address range. -/
  peak : 𝓡 → AsymptoticVector3 → 𝓡
  width : 𝓡 → AsymptoticVector3 → 𝓡
  /-- In case of clearance, selector bin 0, 1 or 2. -/
  bin : Fin 3

def Lane.beats (l : Lane) (x : AsymptoticVector3) : Beats := ⟨l.top, (l.rate · x)⟩

def Lane.keys (l : Lane) := irange 0 l.top

def Lane.window (l : Lane) (s : ℕ) (b p : 𝓡) (x : AsymptoticVector3) :=
  bell s ((p - l.peak b x) / l.width b x)

variable {n : ℕ}

structure Script (n : ℕ) where
  /-- True if there is a pair of clearance slots before the clock slot. -/
  rinse : Bool
  /-- Their (shared) room cutoffs, can be 1 if no rinse. -/
  room : ℕ → AsymptoticVector3 → 𝓡
  lane : Fin n → Lane
  α : 𝓡
  /-- Normalization of the launching profiles (1/α in P and −1 in Q;
  for clearance or clock slots, not the probes). -/
  factor : 𝓡
  mesh : Mesh
  /-- Probe bias density. -/
  ε : 𝓡

/-- Angular spelling of a script.

* `one,two` privileged angular coordinates for the pair of clearance slots
  (may be dummy if not used);
* clock character, per lane;
* probe character per lane, as a function of grid index.
-/
structure Angles (I : Type) (n : ℕ) where
  one : I
  two : I
  clock : Fin n → I → 𝓡
  probe : Fin n → 𝓡 → I → 𝓡
  clkTick : I
  probeTick : I

/-- Angular window half-length for each clearance profile. -/
def R : 𝓡 := 1 / 8

namespace Script
variable (c : Script n)

/-- Elementary schedule requirements. -/
structure Legal : Prop where
  envelope (x) : Fold 64 (c.room · x)
  lane (i x) : Fold 64 ((c.lane i).room · x)
  same (i) (hr : c.rinse) : (c.lane i).room = c.room
  uniqueBin : c.rinse → Function.Injective (fun i => (c.lane i).bin)
  uniqueRoom : c.rinse = false → ∀ x i j,
    (c.lane i).room 64 x ≠ 0 → (c.lane j).room 64 x ≠ 0 → i = j
  top (i) : 0 ≤ (c.lane i).top ∧ (c.lane i).top ∈ cInt ∧ ‖(c.lane i).top‖ ≤ 1
  J : 1 ≤ c.mesh.J
  whole : c.mesh.J ∈ cInt
  linear : c.mesh.bend = none
  step : 0 < c.mesh.step
  tilt : ∀ j ∈ c.mesh.keys, ‖c.α * c.mesh.slope j‖ < 1
  bias : 0 < c.ε

variable {I : Type} (a : Angles I n)

/-! ## Clearance slot masks

These slots are each single-chart with privileged coordinate
of their own. Only used in the rinse case. Levels s of each room
used with strides of 16. Later slots use lower levels. -/

def one (s : ℕ) (x : AsymptoticVector3) := c.room (48 + s) x

/-- Plateau selector in first angle. -/
def latch (s : ℕ) (θ : I → 𝓡) :=
  if c.rinse then blink (R / 16) s (θ a.one) else 1

/-- Unit-square-mass version. -/
def latchHat (s : ℕ) (θ : I → 𝓡) :=
  if c.rinse then bulb (R / 16) s (θ a.one) else 1

def two (s : ℕ) (x : AsymptoticVector3) (θ : I → 𝓡) :=
  c.room (32 + s) x * c.latch a (32 + s) θ

/-- Bin selector in second angle. -/
def bin (i : Fin n) (s : ℕ) (θ : I → 𝓡) : 𝓡 :=
  if c.rinse then
    blink (pocket R 2) s (θ a.two - offset R 2 (c.lane i).bin.val)
  else 1

def binHat (i : Fin n) (s : ℕ) (θ : I → 𝓡) : 𝓡 :=
  if c.rinse then
    bulb (pocket R 2) s (θ a.two - offset R 2 (c.lane i).bin.val)
  else 1

/-! ## Clock and probe masks -/

/-- Base mask at level s. -/
def base (i : Fin n) (s : ℕ) (x : AsymptoticVector3) (θ : I → 𝓡) :=
  (c.lane i).room s x * (c.latch a s θ * c.bin a i s θ)

/-- Clock chart mask. -/
def clock (i : Fin n) (s : ℕ) := c.base a i (16 + s)

def beatRad (i : Fin n) := gap (c.lane i).top

def beatCtr (i : Fin n) := mark (c.lane i).top

def probeRad (i : Fin n) :=
  pocket (c.beatRad i) (2 * c.mesh.J)

/-- A center in the plateau region of the b-th beat.
Grid indices j=-J,...,J get distinct centers. -/
def probeCtr (i : Fin n) (b j : 𝓡) :=
  c.beatCtr i b + offset (c.beatRad i) (2 * c.mesh.J) (j + c.mesh.J)

section
variable [Fintype I]

/-- Probe bin selector in clock phase. -/
def read (i : Fin n) (b j : 𝓡) (s : ℕ) (θ : I → 𝓡) :=
  blink (c.probeRad i) s (a.clock i ⬝ᵥ θ - c.probeCtr i b j)

def readHat (i : Fin n) (b j : 𝓡) (s : ℕ) (θ : I → 𝓡) :=
  bulb (c.probeRad i) s (a.clock i ⬝ᵥ θ - c.probeCtr i b j)

/-- Probe chart mask. -/
def probe (i : Fin n) (b j : 𝓡) (s : ℕ) (x : AsymptoticVector3) (θ : I → 𝓡) :=
  c.base a i s x θ *
    (c.lane i).window s b (c.mesh.slope j) x *
    c.read a i b j s θ

end

/-- Waveform factor depending on label. -/
def fog (i : Fin n) (b j : 𝓡) (x : AsymptoticVector3) :=
  (c.lane i).room 0 x * (c.lane i).window 0 b (c.mesh.slope j) x

/-! ## Mask tags -/

abbrev Use := Cue.Use c.rinse

/-- Legitimate tags: clearance only if rinsing; probes carry two valid indices. -/
@[simp] def OKTag : Tag n → Prop
  | .one | .two => c.rinse
  | .clock _ => True
  | .probe i b j => b ∈ (c.lane i).keys ∧ j ∈ c.mesh.keys

lemma OKTag.use {c : Script n} {t} (h : c.OKTag t) : c.Use t.cue := by
  cases t <;> trivial

section
variable [Fintype I]

def atom (t : Tag n) (s : ℕ) (z : NonlinearStack.Banner.Z I) : 𝓡 :=
  match t with
  | .one => c.one s z.1
  | .two => c.two a s z.1 z.2
  | .clock i => c.clock a i s z.1 z.2
  | .probe i b j => c.probe a i b j s z.1 z.2

def heard (z : NonlinearStack.Banner.Z I) (t : Tag n) : Prop :=
  c.OKTag t ∧ c.atom a t 7 z ≠ 0

end

/-! ## Profiles

In clearance slots the scalar argument w supplied to a wave is the
desired vorticity increment, before spatial taper (thus, negative of
one coefficient of incoming vorticity). -/

def first (w : 𝓡) (x : AsymptoticVector3) (θ : I → 𝓡) :=
  c.factor * w * c.one 0 x * swell R (θ a.one)

def second (w : 𝓡) (x : AsymptoticVector3) (θ : I → 𝓡) :=
  c.factor * w * c.two a 0 x θ * swell R (θ a.two)

/-- Strength at angle, without the normalization `factor`. -/
def dFirst (w : 𝓡) (x : AsymptoticVector3) (θ : I → 𝓡) :=
  w * c.one 0 x * pulse R (θ a.one)

def dSecond (w : 𝓡) (x : AsymptoticVector3) (θ : I → 𝓡) :=
  w * c.two a 0 x θ * pulse R (θ a.two)

section
variable [Fintype I]

def teeth (i : Fin n) (x : AsymptoticVector3) (t : 𝓡) :=
  isum 0 (c.lane i).top fun b =>
    (c.lane i).rate b x * swell (c.beatRad i) (t - c.beatCtr i b)

def bite (i : Fin n) (x : AsymptoticVector3) (t : 𝓡) :=
  isum 0 (c.lane i).top fun b =>
    (c.lane i).rate b x * pulse (c.beatRad i) (t - c.beatCtr i b)

/-- Clock profile. -/
def train (x : AsymptoticVector3) (θ : I → 𝓡) :=
  c.factor * ∑ i, c.clock a i 0 x θ * c.teeth i x (a.clock i ⬝ᵥ θ)

def dTrain (x : AsymptoticVector3) (θ : I → 𝓡) :=
  ∑ i, c.clock a i 0 x θ * c.bite i x (a.clock i ⬝ᵥ θ)

end

/-- Amplitude for a probe at slope index j. -/
def mist (j : 𝓡) :=
  csqrt (c.ε * c.mesh.step) / (1 - c.α * c.mesh.slope j)

def pile (f : Fin n → 𝓡 → 𝓡 → 𝓡) :=
  ∑ i, isum 0 (c.lane i).top fun b => isum (-c.mesh.J) c.mesh.J (f i b)

variable [Fintype I]

/-- Angular waveform. Designed for square average 1. -/
def wave (i : Fin n) (b j : 𝓡) (θ : I → 𝓡) :=
  c.latchHat a 0 θ * c.binHat a i 0 θ *
    c.readHat a i b j 0 θ * tone (a.probe i j ⬝ᵥ θ)

/-- Probe profile (before dial factor). -/
def song (x : AsymptoticVector3) (θ : I → 𝓡) :=
  c.pile fun i b j =>
    c.mist j * c.fog i b j x * c.wave a i b j θ

/-- Dial increments from a prescribed density (by lane, beat, slope, label).
The last argument of density is label, its third argument slope, not
grid index. -/
def issue (density : Fin n → 𝓡 → 𝓡 → AsymptoticVector3 → 𝓡) (ell : 𝓡)
    (x : AsymptoticVector3) (θ : I → 𝓡) :=
  (ell ^ 2 * c.ε)⁻¹ * c.pile fun i b j =>
    c.probe a i b j 1 x θ * density i b (c.mesh.slope j) x

end Script

end PressureFeedback.ApertureScript

end

end OAI.MathematicalPhysics.NavierStokes
