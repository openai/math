module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Complex
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalExtension.Tiles
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Time
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Frequency
public import OAI.Analysis.AsymptoticField.Trajectory.Definition
public import OAI.Analysis.AsymptoticField.Vector

/-!
# Transit estimates, in aperture (unit bore) coordinates

Paper II A11 and A18. Statements use the valuation norms.
Here:
* input `Scene`: velocity accuracy levels for transit;
* output `Sheltered` (in particular, `Transit`).

All fields are per unit of slow time; axis = coordinate 2 (counting from 0).
-/

open OAI.Analysis.AsymptoticField.Trajectory
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Bore
open Analysis.AsymptoticField Set

variable [Scale]

/-! ## Coordinates -/

abbrev BX := 𝓡 × AsymptoticVector3
abbrev Flow := BX → AsymptoticVector3
abbrev Mode := BX → CV

/-- Like the short-slab time interval, but in slow time. -/
def slow : Set 𝓡 := {s | emissionTimescale * s ∈ timeTile.dom}

/-- Area strip, definitionally equal to the inner strip from the bulk files
(but independent of the exterior radius). -/
def strip : Set 𝓡 := {a | PhysicalExtension.Before 0 a ∧ PhysicalExtension.Before a (1 / 2)}

def bore : Set AsymptoticVector3 := {x | area x ∈ strip}

/-- Aperture spacetime, including a collar of the wall. -/
def region : Set BX := slow ×ˢ bore

def near : Set BX := {p | p ∈ region ∧ ‖p.2 2‖ ≤ Real.exp 0.17}

abbrev jp (a : ℝ) := cpowN (a * Ex.g)
abbrev je (a : ℝ) := Real.exp (a * Ex.g)

/-- Before charge startup through this time. (No charge through
a slightly larger interval, for derivative estimates.) -/
def launch : 𝓡 := -1 - (J ^ 10)⁻¹

/-- Anisotropic jet width (time, transverse, axial). -/
def axes (t x z : ℝ) : Set BX :=
  {p | ‖p.1‖ ≤ t ∧ ‖p.2 0‖ ≤ x ∧ ‖p.2 1‖ ≤ x ∧ ‖p.2 2‖ ≤ z}

/-- For spatial rate r and allowed slow-time rate J^100. -/
def box (r : ℝ) : Set BX := {p | ‖p.1‖ ≤ je (-100) ∧ ‖p.2‖ ≤ r⁻¹}

/-- Space directions through valuation size 1/r. -/
def space (r : ℝ) : Set BX := {p | p.1 = 0 ∧ ‖p.2‖ ≤ r⁻¹}

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]

def ds (f : BX → E) := dirDerivWithin univ (1, 0) f

def dx (j : Fin 3) (f : BX → E) := dirDerivWithin univ (0, asymptoticUnitVec j) f

def turn (f : BX → E) (p : BX) := p.2 0 • dx 1 f p - p.2 1 • dx 0 f p

end

/-!
## Velocity estimates before the first averaging

Paper II §§A11.1–4. In the window we need an expansion of the actual bore
velocity for particle control, stronger than the jet read. All estimates
below are in slow time (thus a wave of cylinder amplitude A has speed TA).

For the high packets, it's convenient to truncate to finitely many labels.
We can take this truncation real, using a symmetric set of modes.
-/

/-- K derivatives estimated at rate K transverse and 1 axial, after
demodulation to temporal labels. -/
def kbox : Set BX := axes (je (-100)) ‖K‖⁻¹ 1

def freq (i : Label) := emissionTimescale * Label.ω i

def kShift (i : Label) := TL.k0 (Label.tl i)

abbrev hush := je (-50000)

/-- Zone containing the K slip. -/
def wall (x : AsymptoticVector3) : Prop :=
  ‖area x - 1 / 2‖ ≤ ‖K‖⁻¹ ∧ ‖x 2‖ ≤ Real.exp (0.75 * Ex.b)

open Classical in
/-- Adding slack near the core; gain off core; no K slip away from wall. -/
def kGain (x : AsymptoticVector3) : ℝ :=
  if wall x then
    if ‖x 2‖ ≤ Real.exp (0.1 * Ex.b) then je 10
    else Real.exp (-9 * Ex.b)
  else 0


/-- Demodulate time and (optionally) axial carriers, to take slow derivatives. -/
def demod (ω k : 𝓡) (v : Mode) (p : BX) :=
  wave (ω * p.1 - k * p.2 2) • v p

open Classical in
/-- Leading plate mode and conjugate after temporal demodulation.
`film` is the positive profile, incorporating plate depth; in slow time. -/
def exposure (film : Mode) (i : Label) : Mode :=
  if i = Label.plate then film else
  if i = -Label.plate then fun p => star (film p) else 0

/-- Allowed error velocity from the primary envelopes varying
out on the flanks. -/
structure Flank (f : BX → 𝓡) : Prop where
  size {p} : p ∈ near → JetBound (box 1) f p ‖J‖
  grad {p} : p ∈ near → ∀ j, JetBound (box 1) (dx j f) p hush
  center {p} : p ∈ near → ‖p.2 2‖ ≤ je 50000 → JetBound (box 1) f p hush
  startup {p} : p ∈ near → p.1 ≤ launch → JetBound (box 1) f p hush

def leftover (back : Flow) (f : BX → 𝓡) (base : Flow) (p : BX) :=
  base p - back p - f p • asymptoticUnitVec 2

/-- Allowed error after removing the predicted cap, plate-induced axial
speed, and flank correction, from the whole temporal-low velocity. -/
structure Leftovers (quiet : Set 𝓡) (v : Flow) : Prop where
  size {p} : p ∈ near → JetBound (box 1) v p (je 0.001)
  exterior {p} : p ∈ near → ‖W‖ < ‖p.2 2‖ → JetBound (box 1) v p hush
  startup {p} : p ∈ near → p.1 ≤ launch → JetBound (box 1) v p hush
  calm {p} : p ∈ near → p.1 ∈ quiet → JetBound (space 1) v p (je (-0.7))

structure KBand (i : Label) (v : Mode) : Prop where
  size {p} : p ∈ near → JetBound kbox (demod (freq i) (kShift i) v) p
    (‖emissionTimescale * A‖ * kGain p.2)
  angular {p} : p ∈ near → JetBound kbox (demod (freq i) (kShift i) (turn v)) p
    (‖emissionTimescale * A‖ * kGain p.2)
  div {p} : p ∈ near → ∑ j, dx j v p j = 0
  symm {p} : p ∈ near → ∀ j k, dx j v p k = dx k v p j

abbrev dPrice := ‖emissionTimescale * Ad‖ * ‖kd‖ ^ 30

def dRate : ℝ := ‖kd‖ ^ 5

structure DBand (film : Mode) (i : Label) (v : Mode) : Prop where
  size {p} : p ∈ near → JetBound (box dRate) (demod (freq i) 0 v) p dPrice
  approx {p} : p ∈ near → JetBound (box dRate)
    (fun q => demod (freq i) 0 v q - exposure film i q) p (dPrice / ‖L‖)

def projection (modes : Finset Label) (v : Label → Mode) (base : Flow) (p : BX) :=
  base p + re (∑ i ∈ modes, v i p)

/-- First averaging input.

* `V`: velocity, already including the axial background.
* `back`: explicit leading low field.
* `film`: as in `exposure`.
* `quiet`: optional times with little activity.
-/
structure Scene (quiet : Set 𝓡) (back : Flow) (film : Mode) (V : Flow) where
  reg : RegularOn V region
  size {p} : p ∈ region → ‖V p‖ ≤ ‖emissionTimescale‖ ^ 3
  far {p} : p ∈ region → Real.exp 0.16 < ‖p.2 2‖ → ∀ j, ‖dx j V p‖ ≤ Real.exp (-0.001)
  base : Flow
  reg_base : RegularOn base near
  flanks : ∃ f, Flank f ∧ Leftovers quiet (leftover back f base)
  interior {p} : p ∈ near → area p.2 ≤ 1 / 4 → V p = base p
  modes : Finset Label
  plate : Label.plate ∈ modes
  neg_plate : -Label.plate ∈ modes
  high : ∀ i ∈ modes, ¬Label.low i
  v : Label → Mode
  reg_v : ∀ i ∈ modes, RegularOn (v i) near
  real {p} : p ∈ near → star (∑ i ∈ modes, v i p) = ∑ i ∈ modes, v i p
  k : ∀ i ∈ modes, Label.isK i → KBand i (v i)
  d : ∀ i ∈ modes, Label.isD i → DBand film i (v i)
  projected {p} : p ∈ near → JetBound (space ‖emissionTimescale‖)
    (fun q => V q - projection modes v base q) p (Real.exp (-100))

/-! ## Output -/

/-- Radius above which we have full control (`m` is the cap
degree). Shrinks as a power but with exponent chosen late. -/
abbrev rb (m : ℕ) := jp (-0.04 / m)

abbrev tolerance := Real.exp (-5)
abbrev growth := Real.exp 100

abbrev Bike := CCurve AsymptoticVector3

def Inside (x : Bike) (I : Set 𝓡) : Prop :=
  ∀ t ∈ I, (t, x t) ∈ region

/-- Post ramp-up trajectory. Only impose the approximation where the
trajectory is not too close to the central aperture. -/
structure Passage (m : ℕ) (V : Flow) (x : Bike) (I : Set 𝓡) : Prop where
  inside : Inside x I
  late : ∀ t ∈ I, -1 ≤ t
  smooth : x.Reg I
  err : ∀ t ∈ I, ‖rb m‖ ≤ ‖x t‖ → ‖x.d t - V (t, x t)‖ ≤ tolerance

/-- Criterion met by starting points on room collars. The second rim alternative allows
starting near the axis, as long as |z| is large. -/
structure Entry (m : ℕ) (r : 𝓡) (x : AsymptoticVector3) : Prop where
  norm : ‖rb m‖ < ‖r‖
  tiny : ‖r‖ < 1
  inner : area x ≤ 1 / 8
  width : ‖x 2‖ ≤ je 2
  rim : ‖r‖ ^ 2 < ‖area x‖ ∨ je 1.5 ≤ ‖x 2‖

/-- Clearance from both center and wall. -/
structure Cleared (r : 𝓡) (x : AsymptoticVector3) : Prop where
  away : ‖r‖ < ‖x‖
  collar : area x ≤ 1 / 2 - kd⁻¹ ^ 2 / 100
  width : ‖x 2‖ ≤ je 2

/-- Variation bounds before and after startup; after startup, two-end
confinement and room collar safety. The hypotheses apply on an interval —
thus these estimates are also available when e.g. stopped at a boundary. -/
structure Transit (m : ℕ) (V : Flow) : Prop where
  pre {x : Bike} {s t} : Inside x (Icc s t) → t ≤ -1 →
    x.Tracks (Icc s t) tolerance (Function.curry V) →
    x.Calm (Icc s t) tolerance (Function.curry V) growth
  post {x : Bike} {s t} : Passage m V x (Icc s t) →
    (∀ u ∈ Icc s t, ‖rb m‖ ≤ ‖x u‖) →
    x.Calm (Icc s t) tolerance (Function.curry V) growth
  confines {x : Bike} {s t} : Passage m V x (Icc s t) →
    ‖x s‖ ≤ ‖rb m‖ → ‖x t‖ ≤ ‖rb m‖ →
    ∀ u ∈ Icc s t, ‖x u‖ ≤ ‖rb m‖
  room {x : Bike} {s t r} : Passage m V x (Icc s t) →
    Entry m r (x s) → ∀ u ∈ Icc s t, Cleared r (x u)

/-- Inner bore range for the jet read. -/
def hub : Set BX := {p | p ∈ region ∧ area p.2 < 1 / 8 ∧ ‖p.2 2‖ ≤ 1}

/-- Through charge ramp, a longer bore is relevant due to translation. -/
def long : Set BX :=
  {p | p ∈ region ∧ area p.2 < 1 / 8 ∧ ‖p.2 2‖ ≤ Real.exp (0.14 + 0.4 * Ex.b)}

/-- Compare to an axial translation `slide` up to the end of the charge
startup; to the isolated (unaveraged) `cap` afterwards.
`quiet` can for example include times before commands ever begin. -/
structure NearAxis (V cap : Flow) (slide : 𝓡 → 𝓡) (quiet : Set 𝓡) : Prop where
  slide_ni : NearlyInternal slide
  slide_size (s) : ‖slide s‖ ≤ ‖Bd‖
  slide_zero {s} : -1 ≤ s → slide s = 0
  slide_before {s} : emissionTimescale * s ≤ Time.start → slide s = emissionTimescale * U
  early {p} : p ∈ long → p.1 ≤ launch →
    JetBound {v | ‖v‖ ≤ 1} (fun x => V (p.1, x) - slide p.1 • asymptoticUnitVec 2) p.2 (je (-10000))
  ramp {p} : p ∈ long → p.1 ≤ -1 →
    JetBound {v | ‖v‖ ≤ 1} (fun x => V (p.1, x) - slide p.1 • asymptoticUnitVec 2) p.2 (je 2)
  center {p} : p ∈ hub → -1 ≤ p.1 →
    JetBound {v | ‖v‖ ≤ 1} (fun x => V (p.1, x) - cap (p.1, x)) p.2 (je 0.001)
  calm {p} : p ∈ hub → -1 ≤ p.1 → p.1 ∈ quiet →
    JetBound {v | ‖v‖ ≤ 1} (fun x => V (p.1, x) - cap (p.1, x)) p.2 (je (-0.7))

/-- Velocity transport discrepancy in a time-dependent change
of spatial coordinates mapping old to new. -/
def discrepancy (V W Y : Flow) (p : BX) : AsymptoticVector3 :=
  dirDerivWithin univ (1, V p) Y p - W (p.1, Y p)

/-- Coordinate change averaging the cap. Isolated from the first
averaging (the latter isn't needed near the axis). -/
structure Umbrella (cap averaged : Flow) where
  y : Flow
  reg : RegularOn y hub
  small {p} : p ∈ hub → JetBound (space 1) (fun q => y q - q.2) p (je (-0.6))
  error {p} : p ∈ hub → JetBound (space 1) (discrepancy cap averaged y) p (je (-0.1))
  stays {p} : p ∈ hub → (p.1, y p) ∈ region

/-- Complete dynamics interface. -/
structure Sheltered (m : ℕ) (V cap averaged : Flow) (slide : 𝓡 → 𝓡)
    (quiet : Set 𝓡) : Prop extends Transit m V, NearAxis V cap slide quiet where
  reg : RegularOn V region
  size {p} : p ∈ region → ‖V p‖ ≤ ‖emissionTimescale‖ ^ 3
  umbrella : Nonempty (Umbrella cap averaged)

end HarmonicTransfer.Bore

end

end OAI.MathematicalPhysics.NavierStokes
