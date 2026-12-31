module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Banner.PermissibleAngularDependencies
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.Turn
public import OAI.Analysis.AsymptoticField.SpatialIntegral.Embedding
public import OAI.Analysis.AsymptoticField.SeparatedParameters.Definition

/-!
# Through-aperture geometry

Conditions at reactivation (Paper III RP/RX):

* `Ticket` for the static phases and gates;
* `Rigged` geometry on one time slice;
* angular regularity: `Good` on a slice, `Fresh` in spacetime.

## The ticket

Here and in the accompanying aperture calculus everything is in valuation.
`rate q` means the exponential of `p.B q` (so itself a price in valuation).
A `Ticket` stipulates properties of the static phases and gates on a broad
workspace. Angular space, phases and gates are exactly as in `Banner`.
The conditions express:

* wavelengths in the P range, successively well separated (across slots);
* gates stable on a quantitative neighborhood in earlier angles and labels;
* the phases are locally affine (mod periods) in some volume-preserving
  coordinates and have constant vertical derivatives;
* there are triangular oscillatory directions horizontal in *label* space,
  even when one slot has multiple angles.

The actual label space for the estimates remains Cartesian, with a constant
cap horizontally; the coordinate condition will enable a localized
synchronization argument to preserve the exact cap. Horizontal triangularity
lets us prove exact averaging identities using integration by parts
with horizontal vectors only (so no need to pay for large vertical
label frequencies).
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open SmoothRepresentative
open SpatialIntegral
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.VorticityClearance

open Analysis.AsymptoticField MovingDomain NonlinearStack Set Metric
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

section

variable {I : Type} [Fintype I] [DecidableEq I] {J : ℕ}
variable [p : Params]

abbrev rate (j : ℚ) : ℝ := Real.exp (p.B j)

/-- Angle tuple. -/
abbrev Yaw (I : Type) := I → 𝓡

def length (b : Banner I J) (i : Fin (J + 1)) : ℝ := ‖b.ell i.castSucc‖

namespace Ticket

/-- Forward chart neighborhood. -/
def front (x : AsymptoticVector3) : Set AsymptoticVector3 := ball x (rate 305)⁻¹
/-- Inverse chart neighborhood; a larger ball than needed. -/
def back (y : AsymptoticVector3) : Set AsymptoticVector3 := ball y (rate 303)⁻¹

def chartDirs : Set AsymptoticVector3 := closedBall 0 (rate 300)⁻¹

/-- Phase-chart compatibility, local at the indicated point.
Coordinates `u` are volume-unit and preserve the vertical coordinate. -/
structure Chart (b : Banner I J) (x : AsymptoticVector3)
    (u v : AsymptoticVector3 → AsymptoticVector3) : Prop where
  reg : RegularOn u (front x)
  jet : ∀ q ∈ front x, JetBound chartDirs u q (rate 300)
  height : ∀ q ∈ front x, u q 2 = q 2
  vol : ∀ q ∈ front x, (jacobianWithin univ u q).det = 1
  reg' : RegularOn v (back (u x))
  jet' : ∀ q ∈ back (u x), JetBound chartDirs v q (rate 300)
  left : ∀ q ∈ front x, v (u q) = q
  right : ∀ q ∈ back (u x), u (v q) = q
  affine : ∀ k, ∃ a : AsymptoticVector3, ∃ r : 𝓡,
    let h := fun q => a ⬝ᵥ u q + r
    ∀ q ∈ front x, b.theta q k - h q ∈ cInt ∧
      ∀ j, b.grad k q j = dirDerivWithin univ (asymptoticUnitVec j) h q

def pitchDirs : Set AsymptoticVector3 := closedBall 0 (rate 310)⁻¹

/-- A direction dual to angle k and nearly killing indicated other angles. -/
structure Dart (b : Banner I J) (k : I) (T : Set I)
    (a : AsymptoticVector3 → AsymptoticVector3) : Prop where
  reg : RegularOn a b.W
  jet : ∀ x ∈ b.W, JetBound pitchDirs a x (length b (b.slot k) * rate 390)
  horizontal : ∀ x ∈ b.W, a x 2 = 0
  own : ∀ x ∈ b.W, a x ⬝ᵥ b.grad k x = 1
  small : ∀ x ∈ b.W, ∀ i ∈ T, i ≠ k →
    ‖a x ⬝ᵥ b.grad i x‖ ≤ Real.exp (-2.56 * p.B 360)

end Ticket

/-- The static ticket. -/
structure Ticket (b : Banner I J) : Prop extends ok : b.OK where
  region : OpenRep b.W
  thick : ∀ x ∈ b.W, ball x (rate 300)⁻¹ ⊆ b.W
  long (i) : (rate 483)⁻¹ ≤ length b i
  short (i) : length b i ≤ (rate 471)⁻¹
  gap {i j} : i < j → rate 469.9 * length b j ≤ length b i
  stable {x y θ θ' i a} :
    x ∈ b.W → (x, θ) ∈ b.gate i a →
    ‖y - x‖ ≤ (rate 443)⁻¹ →
    (∀ k, b.slot k < i → ‖θ' k - θ k‖ ≤ (rate 443)⁻¹) →
    (y, θ') ∈ b.gate i a
  chart : ∀ x ∈ b.W, ∃ u v, Ticket.Chart b x u v

  axial (k) : ∃ c, ∀ x ∈ b.W, b.grad k x 2 = c
  pitch (k) : ∀ x ∈ b.W,
    JetBound Ticket.pitchDirs (b.grad k) x (rate 390 / length b (b.slot k))
  triangular {T : Set I} : T.Nonempty → ∃ k ∈ T, ∃ a, Ticket.Dart b k T a

end

/-!
## Geometry for aperture kernel estimates

A rose records pointwise geometry at one time slice. A lane allows
testing that geometry on an extension (when using the kernel on a domain
much thinner in the vertical direction), with a physical clearance test
between lanes.
-/

section

variable [p : Params] {I : Type} [Fintype I] {J : ℕ}

/-- Horizontal rate for fixed-angle geometry. -/
abbrev H := rate 435
/-- Angular rate. -/
abbrev angularRate := Real.exp (2.55 * p.B 360)

/-- Route-independent view: each angular offset gives a function on labels.
Here offsets can be arbitrary; periodicity is a criterion on such functions. -/
abbrev Field (I E : Type) := Yaw I → AsymptoticVector3 → E

/-- Read a field at the indicated labels and angles. -/
def seat {E : Type} (b : Banner I J) (f : Field I E) (z : Banner.Z I) : E :=
  f (z.2 - b.theta z.1) z.1

/-- Spatial movements. Vertical rate Z will be ≥ H. -/
def step (Z : ℝ) : Set AsymptoticVector3 :=
  {h | ‖h‖ < H⁻¹ ∧ ‖h 2‖ < Z⁻¹}

/-- Angular movements. -/
def yaw (I : Type) [Fintype I] : Set (Yaw I) :=
  {θ | ‖θ‖ < angularRate⁻¹}

/-- Unturned cap (like `step`, with weak inequalities). -/
def rowDirs (Z : ℝ) : Set AsymptoticVector3 :=
  {v | ‖v‖ ≤ H⁻¹ ∧ ‖v 2‖ ≤ Z⁻¹}

/-- Seat cap. -/
def seatDirs (I : Type) [Fintype I] (Z : ℝ) : Set (Banner.Z I) :=
  rowDirs Z ×ˢ {v | ‖v‖ ≤ angularRate⁻¹}

/-- Cap after taking sections. -/
def lineDirs (Z : ℝ) : Set AsymptoticVector3 :=
  {v | ‖v‖ ≤ (rate 485)⁻¹ ∧ ‖v 2‖ ≤ Z⁻¹}

/-- Moves between angle locations (modulo periods). -/
def turned (e : Yaw I) :=
  ∃ a ∈ yaw I, ∀ k, (e - a) k ∈ cInt

/-- Allowed kernel workspace and rate. -/
structure Width (b : Banner I J) (W : Set AsymptoticVector3) (Z : ℝ) : Prop where
  tall : rate 485 ≤ Z
  sub : W ⊆ b.W
  region : OpenRep W
  move : ∀ x ∈ W, ∀ h ∈ step Z, x + h ∈ W

/-- A geometry check, at depth R, on a broad patch.
Always check horizontal and angular movements; if `tall`, check also vertical. -/
structure Rose (b : Banner I J) (Z R : ℝ) (Y : Field I AsymptoticVector3) (tall : Prop) : Prop where
  deep : 1 ≤ R
  pose (σ) : IsChange b.W (Y σ)
  horizontal (σ) : ∀ x ∈ b.W, ∀ j, j ≠ 2 →
    ‖(jacobianWithin univ (Y σ) x).col j‖ ≤ rate 366 / R
  inverse (σ) : ∀ x ∈ b.W, ‖(jacobianWithin univ (Y σ) x)⁻¹‖ ≤ rate 366 * R
  fee {x y σ τ} :
    x ∈ b.W → y ∈ b.W → y - x ∈ step Z → (y 2 = x 2 ∨ tall) →
    turned ((b.theta y + τ) - (b.theta x + σ)) →
      ‖Y τ y - Y σ x‖ ≤ (rate 390 * R)⁻¹ ∧
      ‖jacobianWithin univ (Y τ) y * (jacobianWithin univ (Y σ) x)⁻¹‖ ≤ 1

/-- Witness for the lane hypothesis at x. Localizes to a single
depth price R; comparison placement `ext` on broader label space. -/
structure LaneCard (b : Banner I J) (W : Set AsymptoticVector3) (Z : ℝ)
    (Y : Field I AsymptoticVector3) (tall : Prop) (x : AsymptoticVector3) where
  U : Set AsymptoticVector3
  R : ℝ
  ext : Field I AsymptoticVector3
  loc : x ∈ U
  sub : U ⊆ W
  stay : ∀ y ∈ U, ∀ h ∈ step Z, y + h ∈ U
  agree (σ) : EqOn (Y σ) (ext σ) U
  rose : Rose b Z R ext tall
  outside (σ) : ∀ y ∈ W, y ∉ U → (rate 310)⁻¹ ≤ ‖Y σ x - Y σ y‖
  late (i σ τ) : (∀ k, b.slot k < i → σ k = τ k) →
    ‖Y σ x - Y τ x‖ ≤ length b i * rate 468 / R

/-- For each point x, a lane around x. This is a sufficient geometry test;
no need to exhibit a partition into lanes. -/
def Lanes (b : Banner I J) (W : Set AsymptoticVector3) (Z : ℝ)
    (Y : Field I AsymptoticVector3) (tall : Prop) : Prop :=
  ∀ x ∈ W, Nonempty (LaneCard b W Z Y tall x)

/-- Cheaper vertical check, in the case of an angle-independent placement.
Phases can be present; the placement itself is the same on all sections. -/
def Upright (W : Set AsymptoticVector3) (Z : ℝ) (Y : Field I AsymptoticVector3) : Prop :=
  (∀ σ, EqOn (Y σ) (Y 0) W) ∧
  ∀ x ∈ W, ∀ y ∈ W, ∀ h : 𝓡, ‖h‖ < Z⁻¹ →
    MovingDomain.Keel (fun t => Y 0 (x + t • (h • asymptoticUnitVec 2)) -
      Y 0 (y + t • (h • asymptoticUnitVec 2)))

/-- Geometry conditions for the aperture-kernel theorem. -/
def Rigged (b : Banner I J) (W : Set AsymptoticVector3)
    (Z : ℝ) (Y : Field I AsymptoticVector3) : Prop :=
  Lanes b W Z Y True ∨ (Lanes b W Z Y False ∧ Upright W Z Y)

end

/-!
## Angular regularity at reactivation

P fields at one time. `Good` prices the seat at fixed angles, in a
horizontal cap which does *not* pay for the frequencies of the sections.
It also asks the tag conditions (including gatedness).
-/

section

variable [Params] {I : Type} {J : ℕ}

/-- Slicing the aperture at one time; `step` and `yaw` movements. -/
def desk (I : Type) [Fintype I] (W : Set AsymptoticVector3)
    (Z : ℝ) : MovingDomain.Sheet (Banner.Z I) where
  dom := W ×ˢ univ
  dir _ := step Z ×ˢ yaw I

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
  [NormedSpace 𝓡 E]

/-- The angular regularity test, at vertical rate Z (in valuation). -/
structure Good [Fintype I] [DecidableEq I] (b : Banner I J) (W : Set AsymptoticVector3) (Z : ℝ)
    (f : Field I E) : Prop where
  tag : b.TagSlice W (seat b f)
  filed : MovingDomain.HasLineExtensionBound (desk I W Z) (seat b f)

end

/-!
## Reels

Throughout clearance we view P fields by all their simultaneous sections,
currying the offset `σ` before the rest of the variables; estimates still use
the unrolled angle sheet. This makes the use of motions and kernels quite
direct.
-/

variable {I : Type} {J : ℕ} {E : Type}

/-- All-offsets view. -/
abbrev Reel (I E : Type) := Yaw I → 𝓡 × AsymptoticVector3 → E

/-- Unroll the reel at the indicated positions of the angles. -/
def roll (b : Banner I J) (f : Reel I E) (p : SymbolAlgebra.Pt I) : E :=
  f (p.2.2 - b.theta p.2.1) (p.1, p.2.1)

/-- Frame still at one time. -/
abbrev still (f : Reel I E) (t : 𝓡) : Field I E := fun σ x => f σ (t, x)

variable {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
  [NormedSpace 𝓡 E]
variable [Fintype I] [DecidableEq I]

/-- Spacetime version of `Good`, without specializing the spatial cap. -/
structure Fresh (b : Banner I J)
    (L : MovingDomain.Ledger AsymptoticVector3) (f : Reel I E) : Prop where
  tag : b.Tag L.dom (roll b f)
  filed : MovingDomain.HasLineExtensionBound (Ledger.turn L b.da) (roll b f)

end PressureFeedback.VorticityClearance

end

end OAI.MathematicalPhysics.NavierStokes
