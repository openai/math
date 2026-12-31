module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.Geometry
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.RightInverseStations
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WindingPlacementNeck
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ReferenceMotion.Plate
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Haul
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.ShortTimeLaunchEstimates


open OAI.Analysis.AsymptoticField SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Atlas

open Cadence Analysis.AsymptoticField Set PressureFeedback PortEnvironment MovingDomain
open BufferedCylinder (Day Hall)
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale] [p : Params]
variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Act] [Encore]
  [Material.Farm] [LaunchLabels.Address] [WindingPlacement.Interlude]

/-- Time and label (not physical position). -/
abbrev Point := 𝓡 × AsymptoticVector3
/-- Motion. -/
abbrev Pose := Point → AsymptoticVector3

abbrev big (q : ℚ) := Real.exp (p.B q)
abbrev small (q : ℚ) := Real.exp (p.S q)

/-- Powers of `big 800`. -/
abbrev boost (r : ℝ) := Real.exp (r * Cadence.delta)

/-- V marker; bounds both depths on the screens in question. -/
abbrev vega := R₂ nodeV

/-- Common final phase (track 1 launch 0). -/
abbrev J := LaunchDepth.Track.screen t1 0
abbrev full (i : ℕ) : Set Point := LaunchDepth.Track.screen t2 i ×ˢ yard 8

/-- Base depth, decreasing (weakly). -/
abbrev depth := d₂ true

/-- Depth in red, which dips inside the neck. -/
abbrev dipped := d₂ false
abbrev deep (i : ℕ) (t : 𝓡) := big 500 ≤ depth i t

/-- Typical temporal rate width. -/
abbrev breadth (t : 𝓡) := Ports.reach t / big 356

/-- Pointwise comparisons on a sleeve, before daylight pricing.
On J we can compare to T1 reference to a depth-dependent tolerance. -/
structure Legacy [ReferenceMotion.Plate] (S : Set Point) (i : ℕ) (Y : Pose) : Prop where
  vortex : ∀ q ∈ S, ‖MovingDomain.curlY Y (MovingDomain.dot Y) q‖ ≤ big 355 / depth i q.1

  close : ∀ q ∈ S, q.1 ∈ J →
    ‖Y q - ReferenceMotion.Plate.y 0 q‖ ≤ (big 305.1)⁻¹ / depth i q.1
  closeDot : ∀ q ∈ S, q.1 ∈ J →
    ‖MovingDomain.dot Y q - MovingDomain.dot
      (ReferenceMotion.Plate.y 0) q‖ ≤ (big 305.1)⁻¹ / depth i q.1

/-- Temporal prices, including the pair claim through deep regions. -/
structure Dawn (S : Set Point) (i : ℕ) (Y : Pose) : Prop where
  through : ∀ t ∈ (LaunchDepth.Track.screen t2) i,
    Geo.Catch Y (MovingDomain.fibre S t) t (breadth t) (big 356)
  low : ∀ t ∈ (LaunchDepth.Track.screen t2) i, deep i t →
    Geo.Catch Y (MovingDomain.fibre S t) t (small 208)⁻¹ (small 208.6)

/-!
## Spatial claims through cleared placements

On the cleared motions we price movement through spatial windows in the
**original labels** of that motion, regardless of anchors. Throughout the
screen; no claim on longer continuations through still deeper tracks.
-/

abbrev sketch := big 811.2

/-- Directions through spatial widths x, z. Temporal: through breadth. -/
def grid (t : 𝓡) (x z : ℝ) : Set Point :=
  {w | ‖w‖ ≤ breadth t} ×ˢ WindingPlacement.window x z

/-- Mixed rates at horizontal and vertical widths x,z. -/
structure Written (Y : Pose) (q : Point) (x z : ℝ) : Prop where
  position : JetBound (grid q.1 x z) Y q 1
  velocity : JetBound (grid q.1 x z) (MovingDomain.dot Y) q (big 356)

/-- Here even passive residual motion is manageable in the vertical
direction. We'll have particularly good movement through this width. -/
abbrev glassZ := Era.small⁻¹
abbrev glass := WindingPlacement.window (boost (-0.978)) glassZ

/-- Pointwise effects of displacing by v; relative change
of frame, and displacement with and without a recoil factor
(cost of lifting to label increments). -/
structure Fee (Y : Pose) (t : 𝓡) (x v : AsymptoticVector3) : Prop where
  relative : ‖MovingDomain.frame Y (t, x + v) * (MovingDomain.frame Y (t, x))⁻¹ - 1‖ ≤ boost (-0.0003)
  displacement : ‖Y (t, x + v) - Y (t, x)‖ ≤ (big 799)⁻¹
  recoil : ‖Y (t, x + v) - Y (t, x)‖ * ‖(MovingDomain.frame Y (t, x))⁻¹‖ ≤ boost (-0.01)

/-- Stability for pairs, not just infinitesimal changes of frame. -/
def Joint (Y : Pose) (t : 𝓡) (x y v : AsymptoticVector3) : Prop :=
  ‖(Y (t, x + v) - Y (t, y + v)) - (Y (t, x) - Y (t, y))‖ ≤
    ‖Y (t, x) - Y (t, y)‖

abbrev paperX := boost (-0.1)
abbrev paperZ := (vega ^ (2.2 : ℝ))⁻¹
abbrev fineX := (big 500)⁻¹
abbrev roof := boost (-2)
abbrev smoothZ := boost (-1.9)

/-- Size prices relevant to movement. Base depth d. -/
structure Size (F : AsymptoticMatrix3) (d : ℝ) : Prop where
  coarse : ‖F‖ ≤ sketch
  horizontal (j) : j ≠ 2 → ‖F *ᵥ asymptoticUnitVec j‖ ≤ boost 0.9 / d
  shear (j) : j ≠ 2 → ‖F *ᵥ asymptoticUnitVec j‖ * ‖(F⁻¹)ᵀ *ᵥ asymptoticUnitVec 2‖ ≤ big 799
  strain_width : ‖F‖ ≤ boost 1 * d ^ 2

/-- Through spatial windows common to all three geometries;
on top of the temporal claims `Dawn`. -/
structure Glass (S : Set Point) (i : ℕ) (Y : Pose) : Prop where
  size : ∀ q ∈ S, Size (MovingDomain.frame Y q) (depth i q.1)
  paper : ∀ q ∈ S, Written Y q paperX paperZ
  fee {t x v} : (t, x) ∈ S → v ∈ glass → Fee Y t x v
  joint {t x y v} : (t, x) ∈ S → (t, y) ∈ S → v ∈ glass → Joint Y t x y v

/-- Without passive residual, rates even apply through a tall width
on the T1 part of the screen. -/
def Roomy (S : Set Point) (Y : Pose) : Prop :=
  ∀ q ∈ S, q.1 ∈ J → Written Y q fineX roof

/-- Shifts in label. Require strict margin in z for stability of pairs;
CJet bounds below include even the full width. -/
def sunnyShift (t : 𝓡) : Set AsymptoticVector3 :=
  {v | ‖v‖ ≤ boost (-0.978) ∧ ‖v 2‖ < (Era.cap t)⁻¹}

/-- Paying for solar-era widths. -/
structure Sunny (Y : Pose) : Prop where
  ink : ∀ q ∈ Launch.K.domain, Written Y q fineX (Era.cap q.1)⁻¹
  joint {t x y v} : (t, x) ∈ Launch.K.domain → (t, y) ∈ Launch.K.domain →
    v ∈ sunnyShift t → Joint Y t x y v

/-- Rate for short-screen active labels. -/
def Ink (Y : Pose) : Prop :=
  ∀ q ∈ full t2.m, q.2 ∈ WindingPlacement.active → Written Y q fineX (boost (-2.1))

/-!
## Reanchoring through a cleared placement

There is a static horizontal change `ψ` to “late labels.” Think of
the late frame, plotted in the original labels, as anchored to this static
change. Through lane B and post-dip on lane A it is well-priced.
More generally we price *intervals* via path weights.
-/

abbrev Chart := AsymptoticVector3 → AsymptoticVector3

abbrev jac (ψ : Chart) := jacobianWithin univ ψ
def undo (ψ : Chart) := Function.invFunOn ψ (yard 8)

/-- Frame in late coordinates, at the label corresponding to q. -/
def anchored (Y : Pose) (ψ : Chart) (q : Point) :=
  MovingDomain.frame Y q * (jac ψ q.2)⁻¹

/-- The motion expressed in those late coordinates. -/
def late (Y : Pose) (ψ : Chart) : Pose :=
  fun q => Y (q.1, undo ψ q.2)

/-- A small horizontal change of labels. Handles a large
vertical derivative of this change. -/
structure Near (ψ : Chart) : Prop where
  reg : RegularOn ψ (yard 8)
  jet : ∀ x ∈ yard 8, JetBound (WindingPlacement.window fineX smoothZ) (ψ - id) x (boost (-0.008))
  axial : ∀ x ∈ yard 8, ψ x 2 = x 2
  shoulder : ∀ x ∈ yard 8, ∀ j, j ≠ 2 → ‖jac ψ x *ᵥ asymptoticUnitVec j -
    asymptoticUnitVec j‖ ≤ boost (-0.008)
  density : ∀ x ∈ yard 8, ‖(jac ψ x).det - 1‖ ≤ boost (-0.008)
  shear : ∀ x ∈ yard 8, ‖jac ψ x‖ ≤ boost 0.74

/-- Late labels accessible inexpensively in both directions,
despite a possible large shear. -/
structure Canvas (ψ : Chart) : Prop extends Near ψ where
  onto : BijOn ψ (yard 8) (yard 8)
  nearUndo : Near (undo ψ)

/-- Depth-costed estimate both ways on a frame. -/
def Cheap (d : ℝ) (F : AsymptoticMatrix3) :=
  ‖Geo.bar d F‖ ≤ big 500 ∧ ‖(Geo.bar d F)⁻¹‖ ≤ big 500

abbrev preTurn (i : ℕ) (t : 𝓡) := dipped i (min t dipTurn)
abbrev midTurn (i : ℕ) (t : 𝓡) := dipped i (max dipTurn (min t dipEnd))

/-- Weight for paying for movement in both rooms. We pay for depth
variation throughout. Additionally, until dip end, we pay for
variation of the dipped depth. Each factor in the product ranges over ≤ vega
(on our screens). -/
def weight (i : ℕ) (t : 𝓡) :=
  (vega / depth i t * (vega / preTurn i t) * midTurn i t) ^ 2

/-- Where the late anchor tames the frame. -/
abbrev LateAnchor (t : 𝓡) (x : AsymptoticVector3) :=
  t ∈ J ∨ x ∈ WindingPlacement.lanes true ∨ dipEnd ≤ t ∧ x ∈ WindingPlacement.lanes false

def roll (Y : Pose) (x : AsymptoticVector3) (t : 𝓡) := MovingDomain.frame Y (t, x)

/-- Through the whole motion: a partial anchor, and submotion prices
`Afford` using weights (price the frame ratio both ways by a constant
times the weight ratio forwards). Stronger weight in blue.
`lateRate` for intervals in the shallow tail. -/
structure Moor (S : Set Point) (i : ℕ) (Y : Pose) (ψ : Chart) : Prop
    extends Canvas ψ where

  anchor : ∀ q ∈ S, LateAnchor q.1 q.2 →
    Cheap (depth i q.1) (anchored Y ψ q)
  blueRate (x) : x ∈ yard 8 ∩ WindingPlacement.lanes true →
    FinalInsertion.Haul.Afford (LaunchDepth.Track.screen t2 i)
      (fun t => ((depth i t) ^ 2)⁻¹) (big 501) (roll Y x)
  rate (x) : x ∈ yard 8 ∩ WindingPlacement.active →
    FinalInsertion.Haul.Afford (LaunchDepth.Track.screen t2 i) (weight i) (big 501) (roll Y x)
  lateRate (x) : x ∈ yard 8 ∩ WindingPlacement.active →
    FinalInsertion.Haul.Afford
      (LaunchDepth.Track.screen t2 i ∩ (LaunchDepth.Track.suffixBand t1) nodeB)
      (fun _ => 1) ((big 700) ^ 20) (roll Y x)
  price (t) : weight i t ∈ Icc 1 sketch
  mono : Monotone (weight i)

/-!
## Late clears and old geometry

Used e.g. for pressure.

In addition to the reanchoring, we price:

* decomposition of the velocity gradient into vacuum and rank-one
  oscillation, with the components read in the **old** motion;
* comparison even in position pairs, until an absolute error
  near the oscillation scale.
-/

variable [VorticityClearance.Motif]

/-- Transported vertical covector. -/
def normal (Y : Pose) (q : Point) : AsymptoticVector3 :=
  ((MovingDomain.frame Y q)⁻¹)ᵀ *ᵥ asymptoticUnitVec 2

/-- Wave velocity coefficient (so `wave = swing ⊗ normal`). -/
def swing (Y : Pose) (q : Point) : AsymptoticVector3 :=
  let n := normal Y q
  (n ⬝ᵥ n)⁻¹ • ((-Geo.skew Y q) *ᵥ n)

/-- Rank (at most) one part of the velocity gradient. -/
def wave (Y : Pose) (q : Point) : AsymptoticMatrix3 :=
  Matrix.vecMulVec (swing Y q) (normal Y q)

/-- Vacuum part of the velocity gradient.
E.g., for a Guide this is symmetric.
Here `PressureFeedback.Geo.strain` means **full** gradient and
`PressureFeedback.Geo.skew` means (transpose of gradient) - gradient. -/
def vacuum (Y : Pose) (q : Point) : AsymptoticMatrix3 :=
  Geo.strain Y q - wave Y q

abbrev card := boost (-0.006)
abbrev pairCard := boost (-0.0001)

/-- Through the late marker region. -/
def Evening (t : 𝓡) : Prop := t ∈ J ∧ d₁ 0 t ≤ big 526

/-- Comparison in late labels. -/
structure Compare (Y old : Pose) (q : Point) : Prop where
  close : ‖Y q - old q‖ ≤ card
  horizontal (j) : j ≠ 2 → ‖(MovingDomain.frame Y q -
    MovingDomain.frame old q) *ᵥ asymptoticUnitVec j‖ ≤ card
  quiet : ‖vacuum Y q - vacuum old q‖ ≤ card
  skew : ‖Geo.skew Y q - VorticityClearance.rhythm q.2 • Geo.skew old q‖ ≤ card

/-- Applied to the rough placement recharted. -/
structure Pairing (Z old : Pose) : Prop where
  size {t x} : t ∈ J → x ∈ yard 8 → Cheap (d₁ 0 t) (MovingDomain.frame Z (t, x))
  bill {t x} : t ∈ J → x ∈ yard 8 → Written Z (t, x) fineX paperZ
  active {t x} : t ∈ J → x ∈ yard 8 ∩ WindingPlacement.active → Written Z (t, x) fineX smoothZ
  compare {t x} : Evening t → x ∈ yard 8 → Compare Z old (t, x)
  closePair {t x y} : Evening t → x ∈ yard 8 → y ∈ yard 8 →
    ‖(Z - old) (t, x) - (Z - old) (t, y)‖ ≤
      pairCard * (‖x - y‖ ⊔ boost (-0.998))

/-! ### Proxy through evening labels -/

abbrev station := (big 537)⁻¹
def postmark (t : 𝓡) (z : ℝ) : Set Point :=
  {v | ‖v‖ ≤ Ports.reach t * station} ×ˢ WindingPlacement.window station z

abbrev stamp (t : 𝓡) := postmark t station

/-- Cheap through first temporal derivative at no change in scale. -/
structure Ticket {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    (g : Point → E) (q : Point) : Prop where
  bill : JetBound (stamp q.1) g q (big 538)
  fee : JetBound (stamp q.1) (MovingDomain.dot g) q (big 538)

/-- Use the old frame with its vacuum decomposition as proxy.
Here Z is the old motion, on which we read this guide. -/
structure Guide (Z : Pose) (q : Point) : Prop where
  sample : Ticket (MovingDomain.frame Z) q
  strain : Ticket (Geo.strain Z) q
  weight : JetBound (stamp q.1) (fun p => (normal Z p ⬝ᵥ normal Z p)⁻¹) q (big 538)
  det : (MovingDomain.frame Z q).det = 1
  rate (v : AsymptoticVector3) : v 2 = 0 →
    MovingDomain.dot (MovingDomain.frame Z) q *ᵥ v = vacuum Z q *ᵥ (MovingDomain.frame Z q *ᵥ v)
  transport : MovingDomain.dot (normal Z) q = -(vacuum Z q *ᵥ normal Z q)
  trace : (vacuum Z q).trace = 0
  symmetric : (vacuum Z q)ᵀ = vacuum Z q
  ortho : swing Z q ⬝ᵥ normal Z q = 0

/-- Comparison in-place at original labels, through evenings
on the raw domain. The strain oscillation follows the old wave
gated by the clearing rhythm. Spacetime estimates here are rates. -/
structure Stamp (Y Z : Pose) (q : Point) : Prop where
  near : JetBound (postmark q.1 smoothZ)
    (Atlas.normal Y - Atlas.normal Z) q card
  axes (v : AsymptoticVector3) : v 2 = 0 → ‖v‖ ≤ 1 → JetBound (postmark q.1 smoothZ)
    (fun p => (MovingDomain.frame Y p - MovingDomain.frame Z p) *ᵥ v) q card
  error : JetBound (postmark q.1 smoothZ)
    (fun p => Geo.strain Y p - (vacuum Z p + VorticityClearance.rhythm p.2 • wave Z p)) q card

end PressureFeedback.Atlas

end

end OAI.MathematicalPhysics.NavierStokes
