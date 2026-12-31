module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Pulse
public import OAI.Analysis.AsymptoticField.SpacetimeDerivativeBounds
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ClockAgreement
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.BasicFacts


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier.Sharp

open Analysis.AsymptoticField Set
open Real (exp)
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale] [p : Params]

open MovingDomain

/-!
## Raw assumptions for slot geometry

At one aperture island: cleared long and short paths. Include time facts:
their own interval for each; alignment guaranteed on a common suffix;
deep initial portion (of long path) possibly overlapping the suffix;
last low-depths region after the turn (late). The early low-rate
request is expressed as a small time-pair comparison (`moon`),
including its interaction with alignment.
-/

/-- Data for the estimates, in a single sector.

* `e`: horizontal direction. `patch`: label set.
* `V`, `N`: deformation paths (long and short), before the pulses.
* `rV`, `r`: depth scale along these respective paths.
* `sun`: even higher depth test region inside the deep prefix.
* `width`: time directions for the arc regularity tests.
* `shift`: label increments at which to control relative motion. -/
structure Arena where
  c : ClockAgreement.Comparison
  patch : Set AsymptoticVector3
  e : AsymptoticVector2
  V : AsymptoticVector3 → Path
  N : AsymptoticVector3 → Path
  r : 𝓡 → ℝ
  rV : 𝓡 → ℝ
  late : Set 𝓡
  deep : Set 𝓡
  sun : Set 𝓡
  moon : 𝓡 → 𝓡 → Prop
  width : 𝓡 → Set 𝓡
  shift : 𝓡 → Set AsymptoticVector3

namespace Arena
variable (w : Arena)

abbrev d := axis w.e

/-- During arc tests, small relative change. -/
def SmallArc (F : Path) : Prop :=
  ∀ t ∈ w.c.U, ∀ h ∈ w.width t,
    Fare (fun z => F (t + z * h) * (F t)⁻¹ - 1) (spn (-0.02))

/-- Wide neighborhood for label comparisons (for the panel estimates). -/
def wide : Set AsymptoticVector3 :=
  {v | ‖hor v‖ ≤ kp (-0.04) ∧ ‖v 2‖ ≤ (cap 801.35)⁻¹}

structure Times : Prop where
  ok : w.c.OK
  tilt : kp 1.642 ≤ w.c.tilt
  fee : spn 1.09 ≤ w.c.fee
  long (t) : t ∈ w.c.U → ‖t - w.c.a‖ ≤ 1
  short (t) : t ∈ w.c.U' → ‖t - w.c.a'‖ ≤ 1
  r (t) : t ∈ w.c.U' → w.r t ∈ Icc 1 (kp 0.551)
  rV (t) : t ∈ w.c.U → 1 ≤ w.rV t
  turn (t) : t ∈ w.c.U' → kp 0.502 ≤ w.r t →
    ∀ s ∈ uIcc w.c.a' t, kp 0.17 ≤ w.r s
  late : w.late ⊆ w.c.S
  endDepth (t) : t ∈ w.late → w.r t ≤ cap 701
  cover : w.c.U ⊆ w.c.S ∪ w.deep
  deep : w.deep ⊆ w.c.U
  earlier (t) : t ∈ w.deep → kp 0.548 ≤ w.rV t ∧
    ∀ s ∈ uIcc w.c.a t, s ∈ w.deep ∧ w.rV t ≤ cap 799 * w.rV s
  sun (t) : t ∈ w.sun → t ∈ w.deep ∧ cap 810 ≤ w.rV t

  moon (t s) : w.moon t s →
    (t ∈ w.deep ∧ s ∈ w.deep) ∨ (t ∈ w.c.S ∧ s ∈ w.c.S)
  suffix : OrdConnected w.c.S
  through (t s) : w.moon t s → ‖s - t‖ ≤ exp (-p.S 205) ∧ ∀ u ∈ uIcc t s, w.moon t u
  ray (t) : t ∈ w.c.U → ∀ h ∈ w.width t,
    ‖h‖ ≤ spn (-1.084) ∧ ∀ z ∈ slit, t + z * h ∈ w.c.U

/-- Base columns in the deep portion. -/
def DeepBounds (F : Path) : Prop :=
  ∀ t ∈ w.deep,
    (∀ i : Fin 3, i ≠ 2 → ‖F t *ᵥ asymptoticUnitVec i‖ ≤ cap 799 / w.rV t) ∧
    ‖F t *ᵥ asymptoticUnitVec 2‖ ≤ cap 799 * w.rV t ^ 2

structure Ready : Prop extends w.Times where
  unit : w.e ⬝ᵥ w.e = 1
  edge (x) : x ∈ w.patch → ∀ v ∈ wide, x + v ∈ w.patch
  sync (x) : x ∈ w.patch → ClockAgreement.Agreement w.c 128 0 (w.V x) (w.N x)
  span (x) : x ∈ w.patch → ∀ t ∈ w.c.U,
    ‖w.V x t *ᵥ w.d‖ ≤ cap 699.99 / w.rV t
  cost (x) : x ∈ w.patch → ∀ t ∈ w.c.U', ‖w.N x t‖ ≤ kp 8

  deepBounds (x) : x ∈ w.patch → w.DeepBounds (w.V x)
  smallArc (x) : x ∈ w.patch → w.SmallArc (w.V x)
  relative (x) : x ∈ w.patch → ∀ t ∈ w.c.U, ∀ v ∈ w.shift t,
    ‖w.V (x + v) t * (w.V x t)⁻¹‖ ≤ 1
  low (x) : x ∈ w.patch → ∀ t s, w.moon t s →
    ‖w.V x s * (w.V x t)⁻¹‖ ≤ 1

end Arena

/-!
## Pure tickets

Requested from the short-path geometry.

* After one clock shear: column estimates across wide label increments
  and late horizontal tilt.
* After both lens and kick: columns, low-time tests (for the inversion
  through handoff), profile for full plates.
* The latter ticket is for an **auxiliary** script defined on the whole
  island. It doesn't ask for its slopes and amplitudes actually to be
  realized throughout the island.
-/

/-- Allowed tilt. -/
def Sight (a : 𝓡) : Prop := a = α ∨ a = 2 * α

lemma Sight.base : Sight α := .inl rfl

lemma Sight.digit (k : Fin 2) : Sight (α + (k.val : 𝓡) * α) := by
  fin_cases k
  · left; simp
  · right; simp [two_mul]

lemma Sight.norm_α {a} (ha : Sight a) : ‖a‖ = ‖α‖ := by
  rcases ha with rfl | rfl
  · rfl
  · rw [norm_mul, norm_ofNat_col, one_mul]

lemma Sight.norm {a} (ha : Sight a) : ‖a‖ = kp (-1.23) :=
  ha.norm_α.trans ShearAmplifier.norm_α

lemma Sight.ne_zero {a} (ha : Sight a) : a ≠ 0 :=
  norm_pos_iff.mp (ha.norm.symm ▸ Real.exp_pos _)

def strong (a s : 𝓡) : Shot := (-a⁻¹, s)

structure Columns (e : AsymptoticVector2) (F : AsymptoticMatrix3) (R : ℝ) : Prop where
  x : ‖F *ᵥ mk3 e 0‖ ≤ cap 727 * max R⁻¹ (R ^ 2 / bp)
  y : ‖F *ᵥ asymptoticUnitVec 2‖ ≤ cap 727 * max (R ^ 2) (bp / R)
  d : ‖F *ᵥ (GramTriple.mount e 0).d‖ ≤ cap 727 / R

/-- Late ticket (strong slots). -/
structure Wedge (F : AsymptoticMatrix3) (cost : ℝ) : Prop where
  horiz (j : Fin 3) : j ≠ 2 → ‖F *ᵥ asymptoticUnitVec j‖ ≤ cost
  lower : cost⁻¹ ≤ ‖(F⁻¹)ᵀ *ᵥ asymptoticUnitVec 2‖

namespace Arena
variable (w : Arena)

def one (a s : 𝓡) (x) := (strong a s).move w.e w.c.a' (w.N x)

/-- Columns with wide regularity. -/
structure Panel (F : AsymptoticVector3 → Path) : Prop where
  columns (x) : x ∈ w.patch → ∀ t ∈ w.c.U', Columns w.e (F x t) (w.r t)
  disc (x) : x ∈ w.patch → ∀ t ∈ w.c.U', ∀ v ∈ wide,
    Disc (fun z : 𝓡 => F (x + z • v) t)

structure Access : Prop where
  strong (a) : Sight a → ∀ s, ‖s‖ ≤ spn 1.062 → w.Panel (w.one a s)
  wedge (a) : Sight a → ∀ s, ‖s‖ ≤ spn 1.062 →
    ∀ x ∈ w.patch, ∀ t ∈ w.late, Wedge (w.one a s x t) (cap 723)

def MoonFlat (F : Path) (k : AsymptoticVector3) : Prop :=
  ∀ t ∈ w.c.S, ∀ s ∈ w.c.S, w.moon t s →
    ‖(F s)⁻¹ᵀ *ᵥ k‖ = ‖(F t)⁻¹ᵀ *ᵥ k‖

end Arena

structure Lens where
  power : AsymptoticVector3 → 𝓡
  kick : AsymptoticVector3 → Shot
  focus : AsymptoticVector3 → Focus

namespace Lens
variable (l : Lens) (w : Arena)

def start (x : AsymptoticVector3) : Path := w.one α (l.power x) x

def frame (m : 𝓡) (x : AsymptoticVector3) : Path :=
  Shot.move ((l.kick x).slope, m * (l.kick x).dose)
    w.e w.c.a' (l.start w x)

/-- Short-path ticket after the lens and kick. -/
structure Ticket : Prop where
  power (x) : x ∈ w.patch → ‖l.power x‖ ≤ spn 1.062
  kick (x) : x ∈ w.patch → ‖(l.kick x).dose‖ ≤ (cap 719)⁻¹
  panel (m) : ‖m‖ ≤ 1 → w.Panel (l.frame w m)
  low_kick (x) : x ∈ w.patch → w.MoonFlat (l.start w x) (mk3 w.e (l.kick x).slope)
  low_end (x) : x ∈ w.patch → w.MoonFlat (l.frame w 1 x) (final w.e)
  focus (x) : x ∈ w.patch →
    Profile (l.focus x) (state w.e w.c.a' (l.frame w 1 x)) w.late

end Lens

/-!
## Licensing

The slope may be dormant, the pulse may be zero at some points on
an active fiber, and the reset can be partial on its taper. To license
a slot (or a mask pointwise), give a stamp. Require the expected
tilted normals up to this slot, the earlier strong plates as needed,
and eligibility when working at the brush inversion.

Also require a buffer extending this information to nearby positions.
Expressed as pointwise comparisons, not derivative bounds. In particular:

* The shot's slope fixed near its activation point.
* All earlier shots except the brushes are exactly prescribed there.
* If this is a strong shot, dose changes little near an activation.
* If this is a kick, uses the ideal strength times a slowly varying factor.

A stamp does **not** prescribe the waveform of the probe.
-/

structure Stamp where
  tilt : Fin 4 → 𝓡
  power : Fin 4 → 𝓡
  ink : Fin 4 → 𝓡
  lens : Lens

namespace Stamp
variable (s : Stamp)

/-- Full strengths, with arbitrary brush doses (we often set these to zero). -/
def full (brush : Fin 4 → 𝓡) (x : AsymptoticVector3) : Part → Shot
  | .clock j => strong (s.tilt j) (s.power j)
  | .brush j => (s.ink j, brush j)
  | .reset j => strong (s.tilt j) (-s.power j)
  | .lens => strong α (s.lens.power x)
  | .kick => s.lens.kick x

/-- A pointwise branch in the angle shutters. The current shot's
normal is prescribed; its strength may be tapering. -/
structure Plate (i : I) (x : AsymptoticVector3) (q : Address) : Prop where
  slope (r : Part) : r.place ≤ i → (q.1 r.index).slope = (s.full 0 x r).slope
  fill (r : Part) : r.place < i → r.holds → (q.1 r.index).dose = (s.full 0 x r).dose

structure Good (w : Arena) : Prop where
  tilt (j) : Sight (s.tilt j)
  power (j) : ‖s.power j‖ ≤ spn 1.062
  lens : s.lens.Ticket w

/-- Eligibility of the brush-normal appointment. -/
def Open (w : Arena) (j : Fin 4) (x : AsymptoticVector3) : Prop :=
  w.MoonFlat (w.one (s.tilt j) (s.power j) x) (mk3 w.e (s.ink j))

end Stamp

abbrev Ang := Fin 19 → 𝓡
abbrev Stop := AsymptoticVector3 × Ang

/-- Neighborhood shifts for licensing. No comparisons of brush doses. -/
def Close (z z' : Stop) : Prop :=
  ‖hor (z'.1 - z.1)‖ ≤ kp (-0.979) ∧
  ‖(z'.1 - z.1) 2‖ ≤ (cap 810.1)⁻¹ ∧
  ∀ i : Fin 19, i < 17 → ‖z'.2 i - z.2 i‖ ≤ kp (-0.979)

abbrev Stations := Stop → Address

/-- License slot i at p. -/
structure Signed (s : Stamp) (w : Arena) (v : Stations) (i : I) (p : Stop) : Prop where
  good : s.Good w
  open_ (j) : i = (Part.brush j).place → s.Open w j p.1
  plate (q) : Close p q → s.Plate i q.1 (v q)
  slope (q) : Close p q → (v q).k w.e i = (v p).k w.e i
  strong (r : Part) : i = r.place → r.strong →
    ∀ q, Close p q → ‖(v q).dose i - (v p).dose i‖ ≤ kp (-0.9)
  kick : i = Part.kick.place → ∃ m : Stop → 𝓡, ∀ q, Close p q →
    (v q).dose i = m q * (s.lens.kick q.1).dose ∧ ‖m q‖ ≤ 1 ∧ ‖m q - m p‖ ≤ kp (-0.9)

/-- Ordinary station family with licenses for every nonzero dose. -/
structure Arena.Program (w : Arena) (v : Stations) : Prop where
  ready : w.Ready
  access : w.Access
  ordinary {z} : z.1 ∈ w.patch → (v z).Ordinary
  licensed (z i) : z.1 ∈ w.patch → (v z).dose i ≠ 0 → ∃ s, Signed s w v i z

namespace Stamp
variable (s : Stamp)

/-- A low-rate sufficient condition on prescribed strengths (for `Open`). -/
def Admits (w : Arena) (j : Fin 4) (x : AsymptoticVector3) : Prop :=
  ∃ b : 𝓡, s.ink j = tangentSlope (s.tilt j) b ∧ 1 - s.tilt j * b ≠ 0 ∧
    ∀ t ∈ w.c.S, w.moon t t →
      let f u := ((GramTriple.mount w.e (s.tilt j)).push (w.N x u)).shape
      ‖s.power j * (f t).Q‖ ≤ exp (p.S 206) *
        max ‖(f t).r‖ ‖(f t).η + s.power j * PlaneKinematics.Shape.clock f w.c.a' t - b‖

end Stamp

/-! ## Comparisons and prices -/

/-- Same-time comparison. -/
structure Likes (s s' : ShearAmplifier.State) (δ : ℝ) : Prop where
  D : ‖s'.D - s.D‖ ≤ δ * ‖s.D‖
  Q : ‖s'.Q - s.Q‖ ≤ δ * ‖s.Q‖
  r : ‖s'.r - s.r‖ ≤ δ * ‖s.r‖
  eta : ‖s'.η - s.η‖ ≤ δ * ‖s.r‖

/-- State with inverses (for regularity estimates). -/
def Packed (s : ShearAmplifier.State) := (s, s.Q⁻¹, s.D⁻¹)

/-- Temporal rates, with direction `w`. -/
structure Arcing (s : 𝓡 → ShearAmplifier.State) (t w : 𝓡) : Prop where
  D : Fare (fun u => (s (t + u * w)).D - (s t).D) (spn (-0.02) * ‖(s t).D‖)
  Q : Fare (fun u => (s (t + u * w)).Q - (s t).Q) (spn (-0.02) * ‖(s t).Q‖)
  r : Fare (fun u => (s (t + u * w)).r - (s t).r) (spn (-0.02) * ‖(s t).r‖)
  eta : Fare (fun u => (s (t + u * w)).η - (s t).η) (spn (-0.02) * ‖(s t).r‖)
  T : Fare (fun u => (s (t + u * w)).T - (s t).T) (‖w‖ * ‖(s t).Q‖)

namespace Arena
variable (w : Arena)

def shortState (x : AsymptoticVector3) (q : Address) : 𝓡 → State :=
  q.focus w.e w.c.a' (w.N x)

abbrev shortFilm (x : AsymptoticVector3) (q : Address) := q.film w.e w.c.a' (w.N x)
abbrev shortK (x : AsymptoticVector3) (q : Address) (i) :=
  (q.stroke w.e w.c.a' (w.N x) i).K

/-- Through-position comparison, full stamps. -/
structure Chord (x : AsymptoticVector3) (q : Address)
    (y : AsymptoticVector3) (r : Address) : Prop where
  K (i) : ‖r.k w.e i - q.k w.e i‖ ≤ kp (-0.03) →
    ∀ t ∈ w.c.U', ‖w.shortK y r i t‖ = ‖w.shortK x q i t‖
  likes : ∀ t ∈ w.c.U',
    Likes (w.shortState x q t) (w.shortState y r t) (cap 792)⁻¹
  clock : ∀ t ∈ w.c.U',
    ‖(w.shortState y r t).T - (w.shortState x q t).T‖ ≤ bp ^ 2 / cap 792

/-- Through both paths, including positions which fire the probe.
The match does not require a stamp. -/
structure Match (x : AsymptoticVector3) (q : Address) : Prop where
  film (i) : EqOn (q.film w.e w.c.a (w.V x) i) (q.film w.e w.c.a' (w.N x) i) w.c.S
  shape : EqOn (q.focus w.e w.c.a (w.V x)) (w.shortState x q) w.c.S

lemma Match.stroke {w : Arena} {x : AsymptoticVector3} {q : Address} (m : w.Match x q) (i) :
    EqOn (q.stroke w.e w.c.a (w.V x) i).n (q.stroke w.e w.c.a' (w.N x) i).n w.c.S :=
  fun t ht => congrArg (fun A => (Stroke.flash (fun _ => A) (q.k w.e i) (q.g i)).n t)
    (m.film i.castSucc ht)

variable (v : Stations)

abbrev F (z : Stop) := (v z).film w.e w.c.a (w.V z.1)

abbrev stroke (z : Stop) := (v z).stroke w.e w.c.a (w.V z.1)

abbrev K (z : Stop) (i : I) := (w.stroke v z i).K

abbrev shape (z : Stop) := (v z).focus w.e w.c.a (w.V z.1)

/-- Shifts. -/
def Pet (t : 𝓡) (z z' : Stop) : Prop := z'.1 - z.1 ∈ w.shift t ∧ Close z z'

end Arena

end PressureFeedback.ShearAmplifier.Sharp

end

end OAI.MathematicalPhysics.NavierStokes
