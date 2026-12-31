module

public import OAI.Analysis.AsymptoticField.SpacetimeDerivativeBounds
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MatchStatement


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Ports

open Analysis.AsymptoticField HarmonicTransfer Slot Set
open Real (exp)

variable [Scale] [p : Params]

/-- Left-end margin. -/
abbrev leftMargin := exp (-p.B 301)

/-- Suffix window index, one past the warp depth. -/
abbrev suffixLevel := Ex.depth + 1

/-- Smallest level unit near final warp. -/
abbrev horizon := ‖beat suffixLevel‖

/-- Local scale (time until end), floored at final resolution. -/
def reach (t : 𝓡) := max ‖t - last‖ horizon

def head : Set 𝓡 := {t | 0 ≤ t ∨ ‖t‖ < leftMargin}
def tail : Set 𝓡 := {u | u ≤ 1.1 ∨ ‖u - 1.1‖ < 1}

/-- Port clock domain: small left collar, through a right collar at
final resolution (suffix level). -/
def hours : Set 𝓡 := {t | t ∈ head ∧ psi^[suffixLevel] t ∈ tail}

/-- Start of sharp windows (with margin). -/
def sharpLeft : Set 𝓡 := {u | 0.002 ≤ u ∨ ‖u - 0.002‖ < 1}

/-- Allowance at the right of sharp windows. -/
abbrev sharpMargin := exp (-p.B 300)

/-- Parameters of a clock. -/
structure Dial where
  stop : 𝓡
  load : ℝ
  beacon : 𝓡

namespace Dial

variable (d : Dial)

structure OK : Prop where
  stop : d.stop ∈ Icc (0.29 : 𝓡) 0.36
  pos : 0 < d.beacon
  beacon : exp (p.B 301) < ‖d.beacon‖
  load : ‖d.beacon‖ < d.load

def sharpRight : Set 𝓡 := {u | u ≤ d.stop ∨ ‖u - d.stop‖ < sharpMargin}

/-- Normal sharp window. -/
def window := sharpLeft ∩ d.sharpRight

/-- Sharp window in normalized level coordinates; through suffix. -/
def windowAt (k : ℕ) := if k = suffixLevel then sharpLeft ∩ tail else d.window

structure Level (k : ℕ) (t : 𝓡) : Prop where
  le : k ≤ suffixLevel
  mem : psi^[k] t ∈ d.windowAt k

/-- Radius on sharp windows, level `k`. -/
def radius (k : ℕ) := beat k * Nscl ^ 2 / d.beacon

/-- Default radius in valuation. -/
def base (t) := reach t / d.load

open scoped Classical in
def span (t) :=
  if ∃ k, d.Level k t then reach t * ‖Nscl‖ ^ 2 / ‖d.beacon‖ else d.base t

/-- Widths downset. Sharp windows include their radius *exactly*
(not widened to a full valuation ball). -/
def width (t : 𝓡) : Set 𝓡 := {w | ‖w‖ < d.base t ∨ ∃ k, d.Level k t ∧ |w| ≤ d.radius k}

abbrev clock : MovingDomain.Clock := ⟨hours, d.span, d.width⟩

/-- Sufficient for clock domination. -/
structure Sub (d' : Dial) : Prop where
  stop : d.stop ≤ d'.stop
  beacon : d'.beacon ≤ d.beacon
  load : d'.load ≤ d.load

end Dial

/-! ## Port fields normalized at Rc (moving-frame transfers as in Paper II) -/

abbrev Jet := Col (VJet highPort)

/-- Raw history of port coefficients (either port). -/
abbrev Line := 𝓡 → Jet

/-- Read raw exterior jet at the child's clock, warped at final depth. -/
def child {E : Type} [Zero E] (j : 𝓡 → E) (t : 𝓡) :=
  if 1 ≤ t then j (warp (psi t)) else 0

/-- Exterior incident. -/
def exterior (j : Line) (t : 𝓡) : AsymptoticVector3 → AsymptoticVector3 :=
  singFieldR t (child j t)

/-- Incident field for a pair of port histories. -/
def incident (h j : Line) (t : 𝓡) : AsymptoticVector3 → AsymptoticVector3 :=
  regField (h t) + exterior j t

/-- Regular transfer. -/
def inward (h : Line) (s : 𝓡) :=
  Slot.down (phi s) (h (phi s))

/-- Exterior transfer. -/
def outward (j : Line) (t : 𝓡) :=
  Slot.upR t (child j t)

/-- Vanishes through `a` (no assertion outside `hours`). -/
def Mute {E : Type} [Zero E] (f : 𝓡 → E) (a : 𝓡) : Prop :=
  ∀ t ∈ hours, t ≤ a → f t = 0

/-- Muted threshold for exterior jets. -/
def startup : 𝓡 := 0.003

/-- Pin-to-strip spacer. -/
abbrev spacer : 𝓡 := cpowN (-p.S 209)

namespace Dial

variable (d : Dial)

/-- Regular history pinned here. -/
def pin := Icc (0.004 : 𝓡) (d.stop - 2 * spacer)

/-- Buffer around pin; regular correction supported there (`RI.l1`). -/
def strip := Icc (0.0035 : 𝓡) (d.stop - spacer)

end Dial

end PressureFeedback.Ports

end

end OAI.MathematicalPhysics.NavierStokes
