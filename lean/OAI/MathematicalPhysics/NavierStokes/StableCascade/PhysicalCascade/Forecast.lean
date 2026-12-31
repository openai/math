module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.Definition
public import OAI.Analysis.AsymptoticField.VectorRepresentatives
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Lens


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.IncompressibleFlow
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.PhysicalCascade

open Analysis.AsymptoticField Calendar Set
open scoped FastVector

/-! ## Wind comparison -/

/-- A predicate at raw knots requiring a field (e.g. an encountered
velocity) to match its nominal prediction, through first order. -/
class Propellant where
  MatchesWind : (i a j : ℕ) → (x : R3) → (R3 → R3) → Prop

export Propellant (MatchesWind)

section

open Guard
open scoped FastCol

variable [Scale] [Params] [Keel]

def NearWind (v : RepresentativeSequence (R3 → R3))
    (x h : RepresentativeSequence R3) (s : 𝓡) (y k : AsymptoticVector3) : Prop :=
  VNear (fun i => v i (x i)) (Keel.v s y) (micro 291) ∧
  VNear (fun i => fderiv ℝ (v i) (x i) (h i)) (fderiv 𝓡 (Keel.v s) y k) (micro 291)

/-- Interpretation of the wind match. Raw field observations, including
effects on variations, represent corresponding sharp observations of
the reference field, up to tiny errors. -/
class Atmosphere [Calendar] [Propellant] : Prop where
  exterior {a j : RepresentativeSequence ℕ} {x h : RepresentativeSequence R3}
    {s y k} {u : RepresentativeSequence (R3 → R3)} :
    Represents (fun i => time i (a i) (j i)) s → VRep x y → VRep h k → ‖k‖ ≤ 1 →
    (Ev i, MatchesWind i (a i) (j i) (x i) (u i)) →
    NearWind u x h s y k

end

/-! ## Wind script -/

variable [Scale] [base : Params] [Calendar] [Almanac]

abbrev inkGain (i : ℕ) := Real.exp (Score.xpow 0.2 i)

namespace Score

namespace Chamber

/-- Which chamber seal is relevant (on this side of the leave step). -/
def Part (i a b c : ℕ) : Chamber → Prop
  | .minus => a = 0 ∧ c ≤ leave i
  | .main => a = 0 → leave i + 1 ≤ b

def start : Chamber → ℕ → ℕ
  | .minus => arr
  | .main => land

/-- In a chamber's part: this knot has its seal available. -/
def Awake (r : Chamber) (i a j : ℕ) : Prop :=
  a ≠ 0 ∨ r.start i ≤ j

/-- Chamber level at a knot. -/
abbrev level (r : Chamber) (i a j : ℕ) : R3 → ℝ :=
  r.stamp i (time i a j)

def Cool (r : Chamber) (i a j : ℕ) (x : R3) : Prop :=
  a ≠ 0 ∨ r.start i < j → r.level i a j x ≤ 0.70

end Chamber

structure BayPad (i a b c : ℕ) (y x : R3) : Prop where
  room : |Q i (time i a b) y - Q i (time i a c) x| ≤ pad
  pocket : a ≠ 0 → |E i (time i a b) y - E i (time i a c) x| ≤ pad

abbrev noiseStop (i : ℕ) := (vpow 0.5 i)⁻¹

/-- Data along a walk, in forward time index. -/
structure Route where
  u : ℕ → Flow
  dt : ℕ → ℝ
  y : ℕ → R3
  z : ℕ → R3
  m : ℕ → (R3 →L[ℝ] R3)

namespace Route
variable (f : Route)

def pos (j : ℕ) : R3 := f.y j - f.z j

/-- A walk (any segment; noise and matrix may already be accumulated
at the terminal point). -/
structure Walk (i a b c : ℕ) : Prop where
  order : b ≤ c
  timing {j} : j ∈ Ico b c → |f.dt j - delta i a j| ≤ delta i a j / vpow 0.1 i
  step {j} : j ∈ Ico b c →
    f.pos (j + 1) - f.pos j = f.dt j • f.u j (f.y (j + 1)) ∧
    f.m j = f.m (j + 1) * Cubature.amp (f.dt j) (f.u j) (f.y (j + 1))
  noise {j} : j ∈ Icc b c → ‖f.z j‖ ≤ 2 * noiseStop i

def gain (b c : ℕ) (cost : ℝ) : Prop :=
  f.m c = 1 → ‖f.m b‖ ≤ cost

/-- Step comparison. -/
structure Like [Propellant] (i a j : ℕ) : Prop where
  bay : f.y (j + 1) ∈ bay i a j 0.04
  wind : Positive i j → MatchesWind i a j (f.y (j + 1)) (f.u j)

/-- Wind comparison available step-by-step, arrival in the bay. -/
structure Script [Propellant] (i a b c : ℕ) : Prop extends f.Walk i a b c where
  bay : f.y c ∈ bay i a c 0.06
  like {j} : j ∈ Ico b c → f.Like i a j

/-- Exterior conclusions: seal drifts and (for a cool arrival) gain;
also reserve endpoints on two full arcs. -/
structure Return (i a b c : ℕ) : Prop where
  bay : BayPad i a b c (f.y b) (f.y c)
  level {r : Chamber} : r.Part i a b c → r.Awake i a b →
    |r.level i a b (f.y b) - r.level i a c (f.y c)| ≤ pad
  toll {r : Chamber} : r.Part i a b c → r.Cool i a c (f.y c) → f.gain b c (inkGain i)
  arr : a = 0 → b = 0 → c = Calendar.arr i → f.y c ∈ clean i 0.48 →
    f.y b ∈ launchBall i ∧ f.gain b c (rcpow 0.01 i)
  send : a = 0 → b = leave i + 1 → c = K i → f.y c ∈ send i →
    f.y b ∈ clean i 0.14
  packet : a = 0 → b = leave i + 1 → c = K i → f.y c ∈ packet i →
    f.y b ∈ protectedBall i 0.003 ∧ f.gain b c (ratio i ^ 2 / rc i)

end Route

variable [Propellant]

class Sound (i : ℕ) : Prop where
  script {f : Route} {a b c} : f.Script i a b c → f.Return i a b c

class WindSound : Prop where
  good : Ev i, Sound i

end Score

/-! ## Observations -/

open Score

variable [Markers] [Cinema]

/-- Vorticity residual in a snapshot. -/
def Spot.error (s : Spot) (u : Flow) (x : R3) : R3 :=
  curl u x - s.q x

/-- Observation budget at a knot *about to use* the control. -/
abbrev Observation (i : ℕ) (p : GeoBudget) (a j : ℕ) (f : Film) (u : Flow) : Prop :=
  (f.site i a j).Obs p a (f.raw a j) u

/-- Unit-time deformation allowance. -/
abbrev Score.rate (i : ℕ) := vpow 0.0005 i

/-- Control of the velocity and derivative, and agreement with the
reference wind. Agreement wanted on positive steps in active years
(subject to main-chamber clearance; corners classified by knot
rather than marker time alone). -/
def Score.Control [Propellant] (i a j : ℕ) (u : Flow) : Prop :=
  ∀ ⦃x⦄, x ∈ bay i a j 0.04 →
    ‖u x‖ ≤ high 951 i ∧
    (Positive i j →
      ‖fderiv ℝ u x‖ ≤ rate i ∧
      ((Chamber.main.Awake i a j → Chamber.main.level i a j x ≤ 0.74) →
       MatchesWind i a j x u))

class Weather [Propellant] (i : ℕ) : Prop where
  reaches {p a j f u} : a ≤ active → Cost i p → Roll i a f → Observation i p a j f u →
    Control i a j u

class Forecast [Propellant] : Prop where
  good : Ev i, Weather i

end StableCascade.PhysicalCascade

end

end OAI.MathematicalPhysics.NavierStokes
