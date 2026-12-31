module

public import OAI.Analysis.AsymptoticField.SeparatedParameters.Separated
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Vertical.Traverse
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Cell.Kernel
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SeedResponse.Line
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Pulse


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier.Cell

open Analysis.AsymptoticField Set
open Real (exp)
open scoped FastCol

open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate
open SeedResponse

variable [Scale]

/-- (plane momentum, normalized transverse velocity),
(displacement, shear and its second derivative). -/
abbrev Spot := (𝓒 × 𝓒) × (𝓒 × 𝓡 × 𝓡)

namespace Spot
variable (z : Spot)

def r := z.1.1
def v := z.1.2
def f := z.2.1
def P := z.2.2.1
def edge := z.2.2.2

/-- Velocity reading of a spot. -/
def flux (s : State) (v : PlaneKinematics.Shape) :=
  v.Q * (-cEnergy z.r + cEnergy z.v)
  + 2 * s.D * v.η * cre (conj z.r * z.v)
  - 2 * (v.D / s.D) * s.Q * cEnergy z.v

/-- Full reading including displacement. -/
def load (s : State) (v : PlaneKinematics.Shape) :=
  z.flux s v - v.Q * z.P * z.edge * cEnergy z.f

/-- Wave velocity from a pre-shear triad. -/
def u (s : State) (R : GramTriple) : VecC :=
  let a := s.D • z.v
  fun i => R.X i • (s.Q • z.r - s.η • a) + R.Y i • a

/-- Energy tensor at a pre-shear triad. -/
def tensor (s : State) (R : GramTriple) :=
  energy (z.u s R) (z.P • s.Q • R.X) (z.edge • s.Q • R.X) z.f

end Spot

/-- From the two ports. -/
def amplitudes (p m : 𝓒) := ((p - m) / 2, cI * ((p + m) / 2))

def spot [Params] (b : Bed) (s : State) (f : Row) (y : 𝓡) : Spot :=
  let port := fun σ => -R b s (harmonic 1) σ (b.charge f) y
  (amplitudes (port 1) (port (-1)), f y, b.P y, b.edge y)

/-- Background data for a calibrated cell, including pre-frame and
background vorticity coefficient. -/
structure Scene extends Rig where
  e : AsymptoticVector2
  F : 𝓡 → AsymptoticMatrix3
  spin : 𝓡

namespace Scene
variable [Params] (s : Scene)

def tri := GramTriple.mount s.e α₂

def pre (t : 𝓡) := s.tri.push (s.F t)

def flash (w : 𝓡) := Stroke.flash s.F s.tri.ky ((w / α₂) • asymptoticUnitVec 2)

def stroke (y) := s.flash (s.W y)

def spinAt (y) := s.spin + s.W y

def film : Stage where
  tri := s.tri
  F t y := (s.stroke y).child s.start t
  B _ y := crossHat (s.spinAt y • s.tri.d)
  v t y := (s.flash (s.P y)).N t
  v'' t y := (s.flash (s.edge y)).N t
  edge _ := s.edge

/-- Post metric variation (as in Echo). -/
def dG (M : 𝓡 → AsymptoticMatrix3) (t y : 𝓡) :=
  let N := (s.stroke y).carry s.start M t
  (s.film.F t y)ᵀ * (N + Nᵀ) * s.film.F t y

/-- Setup through a given interval. -/
structure Ready (I : Set 𝓡) : Prop extends fitted : s.toRig.Fitted I where
  unit : s.e ⬝ᵥ s.e = 1
  unique : UniqueDiffOn 𝓡 I
  reg : RegularOn s.F I
  det : ∀ t ∈ I, (s.F t).det = 1
  shape_pre : ∀ t ∈ I, (s.pre t).shape = (s.s t).1
  clock_pre : ∀ t ∈ I, (s.s t).T = intervalIntegral s.start t (fun u => (s.s u).Q)
  cost : ∀ t ∈ I, ‖s.F t‖ ≤ cap 811.66
  strength : ‖s.spin‖ ≤ cap 811.66

/-- Geometry of shear seen by the cell. -/
structure Sound (t y : 𝓡) : Prop where
  plane : (s.pre t).d ⬝ᵥ s.film.v t y = 0
  edge : (s.pre t).x ⬝ᵥ s.film.v'' t y = s.edge y

/-- Spot at pre-triad in a mode. -/
def point (h : Bool) (t y : 𝓡) := spot s.toBed (s.s t) (s.mode h t) y

end Scene

end PressureFeedback.ShearAmplifier.Cell
end

/-!
## Geometry and the two mixed variables

Work in parcel labels. `Leg.F` is the final deformation matrix.
`Leg.R` the label triad, with axis d. Transverse legs `A` and `B`:
the x column projected off the axis, and the y column also projected
off A (all orthogonality in physical space, i.e., after F). Q:
inverse squared physical length of A. D: length of the physical axis.
l: shear slope; amount of A subtracted in forming B.

Use r: residual of momentum in direction A; v: normalized transverse
velocity. These are what we can read through resolvents. They recover
velocity itself by an algebraic formula.
-/

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier.Cell

open Analysis.AsymptoticField SeedResponse Set
open scoped Matrix Matrix.Norms.Elementwise FastCol

variable [Scale]

namespace Velocity

/-- The instantaneous geometry of a final-slot cell. -/
structure Leg where
  R : GramTriple
  F : AsymptoticMatrix3
  Q : 𝓡
  D : 𝓡
  l : 𝓡

namespace Leg

variable (s : Leg)

/-- Project off axis in physical space. -/
def out (a : AsymptoticVector3) :=
  a - (((s.F *ᵥ s.R.d) ⬝ᵥ (s.F *ᵥ a)) * s.D⁻¹ ^ 2) • s.R.d

/-- Label x leg corrected by an axial term. -/
def A := s.out s.R.x

/-- Label y leg corrected by axial and x terms. -/
def B := s.out s.R.y - s.l • s.A

/-- Label velocity recovered from (r,v) and the momentum forcing b. -/
def velocity (r v : 𝓒) (b : VecC) : VecC :=
  (s.Q • (r + SeedResponse.dot s.A b)) • cVec s.A +
    (s.D • v) • cVec s.B +
    (s.D⁻¹ ^ 2 • SeedResponse.dot s.R.d b) • cVec s.R.d

end Leg


/-- Data of a velocity pivot at one time. -/
structure Desk where
  bed : Bed
  s : State
  p : Pitch
  tri : GramTriple
  F : 𝓡 → AsymptoticMatrix3
  Ω : 𝓡 → 𝓡

/-- Divergence and momentum right hand side pair. Momentum first. -/
abbrev Ink := 𝓡 → VecC × 𝓒

namespace Desk
variable (d : Desk)

def leg (y : 𝓡) : Leg :=
  ⟨d.tri, d.F y, d.s.Q, d.s.D, d.bed.slope d.s y⟩

def ik : 𝓒 := cI * d.p.k d.s

def res (σ) := R d.bed d.s d.p σ

variable (b : Ink) (h : Row)

def M (y : 𝓡) :=
  -(d.p.j * SeedResponse.dot (d.leg y).B (b y).1) - d.Ω y * h y
def N (y : 𝓡) :=
  (d.s.D : 𝓒)⁻¹ * (b y).2 - d.ik * SeedResponse.dot (d.leg y).A (b y).1

/-- Direct source in the σ port before accounting for displacement. -/
def message (σ y : 𝓡) :=
  d.M b h y - (σ • cI) * d.N b y

def direct (σ : 𝓡) : Row :=
  d.res σ (d.message b h σ)

/-- Source to use in scalar equation (`h`: memory of divergence). -/
def source (y : 𝓡) :=
  d.s.D • (amplitudes (d.direct b h 1 y) (d.direct b h (-1) y)).2

variable (f : Row)

def port (σ : 𝓡) : Row :=
  d.direct b h σ - d.res σ (d.bed.charge f)

/-- Reconstructed pair (r,v). -/
def mix (y : 𝓡) :=
  amplitudes (d.port b h f 1 y) (d.port b h f (-1) y)

def vel (y : 𝓡) :=
  (d.leg y).velocity (d.mix b h f y).1 (d.mix b h f y).2 (b y).1

/-- Recovered pressure (`f₀`: launch; `m`: momentum seed, vertical). -/
def press [Params] (f₀ m : Row) (y : 𝓡) : 𝓒 :=
  ((d.mix b h f y).1 - (α₂ * m y - d.Ω y * (f y - f₀ y))) / d.p.j

end Desk

end Velocity

/-! ## The solution -/

open Velocity

variable [Params]

namespace Scene
variable (s : Scene)

def desk (p : Pitch) (t : 𝓡) : Desk :=
  ⟨s.toBed, s.s t, p, s.tri, s.film.F t, s.spinAt⟩

/-- Memory of divergence input. -/
def memory (b : Lag) (t y : 𝓡) := intervalIntegral s.start t fun u => (b u y).2

/-- Source for scalar displacement evolution. -/
def source (p : Pitch) (b : Lag) (t : 𝓡) :=
  (s.desk p t).source (b t) (s.memory b t)

/-- Vertical momentum seed from displacement at start. Used only in synthesis, where
pitch is harmonic and seeded launches can only occur in the fundamental harmonic. -/
def seat (f : Cloth 𝓒) :=
  vertical (s.charge (f s.start))

/-- Velocity and pressure from a displacement. -/
def play (p : Pitch) (b : Lag) (f : Cloth 𝓒) : Lag := fun t y =>
  let d := s.desk p t
  (d.vel (b t) (s.memory b t) (f t) y,
   d.press (b t) (s.memory b t) (f t) (f s.start) (s.seat f) y)

/-- Contour response, including the launch tuning. -/
def contour (n : ℕ) (b : Lag) :=
  s.answer n (s.source (harmonic n) b)

/-- Controlled solution with both inputs, returning also the vertical seed. -/
def beat (n : ℕ) (b : Lag) : Lag × Row :=
  (s.play (harmonic n) b (s.contour n b), s.seat (s.contour n b))

def noDiv (g : Source) : Lag := fun t y => (g t y, 0)

/-- Fundamental controlled solution (no divergence input). Report tuning coefficient. -/
def response (g : Source) : Fix where
  z := (s.beat 1 (noDiv g)).1
  coeff := s.coeff 1 (s.source (harmonic 1) (noDiv g))

/-- One of the two opposite waves. -/
def ray (h : Bool) : Ray where
  z := s.play (harmonic 1) 0 (s.mode h)
  m := s.seat (s.mode h)
  f := s.mode h
  clip := s.clip h

/-- Reciprocal of the calibrated sensing normalization. -/
def amp :=
  s.bridge / (harmonic 1).j

def duo : Duo :=
  ⟨s.ray true, s.ray false, s.amp⟩

/-- Full output strip: Lag, vertical seed and coefficient. -/
def take (n : ℕ) (g : Lag) (t y : 𝓡) :=
  ((s.beat n g).1 t y, (s.beat n g).2 y, s.coeff n (s.source (harmonic n) g))

/-! ## Laws -/

variable (I : Set 𝓡)

/-- Sounding with an arbitrary positive harmonic. -/
structure Sounding (n : ℕ) (g z : Lag) (m : Row) : Prop where
  beat : ∀ t ∈ I, ∀ y, s.film.Beat s.start t y z
    ((g t y).1 + Pi.single 2 (m y)) (g t y).2 (harmonic n).j
  primary : n ≠ 1 → m = 0
  price {M} : Within I g M →
    Within I z (cap 811.9 * M) ∧ ∀ y, ‖m y‖ ≤ cap 811.9 * M

/-- Calibrated waves and controlled response. -/
structure Plays : Prop where
  pair : s.duo.Pair s.film I s.start (fun t => Real.log (s.gainAt t)) (cap 811.9)

  energy (h) : ∀ t ∈ I, ∀ y, let r := s.ray h
    SeedResponse.energy (act (s.film.F t y) (r.z t y).1) (s.film.v t y) (s.film.v'' t y)
      (r.f t y) = (s.point h t y).tensor (s.s t) (s.pre t)

  beat {n g} : 1 ≤ n → Wrap I g → Bdd I g →
    s.Sounding I n g (s.beat n g).1 (s.beat n g).2
  linear {n g f k} (a b : 𝓒) : 1 ≤ n → Wrap I g → Bdd I g → Wrap I f → Bdd I f →
    EqOn k (a • g + b • f) I →
      EqOn (s.take n k) (a • s.take n g + b • s.take n f) I

  works {g} : Wrap I g → Bdd I g →
    (s.response g).Works s.film I s.start s.duo g (cap 812.91)
  cal {g M} : Wrap I g → Bdd I g → RegularOn M I → (∀ t ∈ I, (M t).trace = 0) →
    (s.response g).Calibrated s.film I s.start s.stop s.duo g M (s.dG M) (cap 812.91)

end Scene

open Vertical

/-- Laws required of a velocity solution construction. -/
structure PlaysVelocity : Prop where
  tensor (z : Spot) {R : GramTriple} {t : State} : R.Valid → R.shape = t.1 →
    (z.tensor t R)ᵀ = z.tensor t R ∧ z.tensor t R *ᵥ R.d = 0 ∧
    ∀ M : AsymptoticMatrix3, M.trace = 0 →
      (Mᵀ * z.tensor t R).trace = z.load t (R.dshape M)

  shear {s : Scene} {I} : s.Ready I → ∀ t ∈ I, ∀ y, s.Sound t y

  tuned {s : Scene} {I} : s.Ready I → s.toRig.Armored →
    Tuned ⟨s.start, s.stop⟩ s.e s.focus s.film.G s.film.B

  plays {s : Scene} {I} : s.Ready I → s.toRig.Primed I → s.Plays I

  /-- No final shear active. -/
  still {e : AsymptoticVector2} {r : Relay.Watch} {F B : 𝓡 → AsymptoticMatrix3} :
    e ⬝ᵥ e = 1 →
    (∀ t ∈ r.span, (F t).det = 1 ∧ Panel.Axial e (B t) ∧
        ‖F t‖ ≤ cap 811.8 ∧ ‖B t‖ ≤ cap 811.8) →
    ∀ w : 𝓡 → ℝ, (∀ t ∈ r.span, 0 < w t) →
      ∀ n : ℕ, 1 ≤ n → Tine r (Vertical.wave e) (twist e n 0)
        (fun t _ => (F t)ᵀ * F t) (fun t _ => B t) w (fun _ _ => 1)

class VelocityTheory : Prop where
  law [Scale] [p : Params] [Separated p] : PlaysVelocity

end PressureFeedback.ShearAmplifier.Cell

end

end OAI.MathematicalPhysics.NavierStokes
