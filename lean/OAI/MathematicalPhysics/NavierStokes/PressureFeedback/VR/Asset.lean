module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VR.Reel
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Lens
public import OAI.Analysis.AsymptoticField.SmoothRepresentative.Definition

/-!
# Real representatives of the flat geometry

The realization API (Paper III RZ.n); see Reel for the geometric inputs.

The output includes

* masks and lanes for the camera;
* flat data for Solver nominal assets, with the Slate packet claims;
* smoothness and representation credentials for the positions
  and vorticity;
* raw lens for registration.

It does not include

* chart or wall data;
* velocity laws, world currents;
* transfer of geometric inequalities such as the movement tests —
  use the smooth representation.

The true and muted (no-probe) views live side-by-side.
-/

open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.VR

open Analysis.AsymptoticField ChamberPackets Set Filter
open scoped FastCol FastVector Matrix Matrix.Norms.Elementwise ContDiff

/-! ## Probe-muted geometry

Conclusion for use with both VI and the probe-mode return argument.
-/

section
variable [Scale]

def mean {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E] (f : Pt → E) (x : Pt) : E :=
  intervalIntegral 0 1 fun z => f (cycle x z)

def Footage.mute (y : Footage) : Footage :=
  { y with Y := mean y.Y }

def Stage.muted (l : Stage) (x : AsymptoticVector3 × Ang) : AsymptoticVector3 :=
  mean (still l.η) (0, x)

variable [b : Params]

/-- Tolerance for differences due to muting. -/
def tol := Real.exp (b.B 878 - b.B 900 / 2)

/-- Enlarge an aperture to include unit-size probe moves. -/
def sunny (A : Set Pt) : Set Pt :=
  {v | ∃ w ∈ A, ∃ z, ‖z‖ ≤ 1 ∧ v = cycle w z}

def Wide {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    (s : Screen) (I : Set 𝓡) (Ω : Set AsymptoticVector3) (f : Pt → E) : Prop :=
  ∃ r A, ∀ x ∈ scope I Ω, JetBound (sunny (cap s r rough x.2.1)) f x A

/-- Probe resolved. In particular, full unit-cost probe
direction and nearly the same values after muting. -/
structure Resolve {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    (s : Screen) (I : Set 𝓡) (Ω : Set AsymptoticVector3) (f : Pt → E) : Prop where
  reg : RegularOn f (scope I Ω)
  wide : Wide s I Ω f
  quiet : Hush s I Ω f
  period : Loop I Ω f
  near (x) : x ∈ scope I Ω → ‖mean f x - f x‖ ≤ tol

/-- Take-away claims for use even *before* realization.

Frame statements used e.g. in the shifted coordinates.
Reconstructs the frame of the muted geometry. -/
structure Clear (s : Screen) (I : Set 𝓡) (Ω : Set AsymptoticVector3) (y : Footage) : Prop where
  image : Resolve s I Ω y.Y
  jacobian : Resolve s I Ω y.F
  mean (x) : x ∈ scope I Ω → y.mute.F x = intervalIntegral 0 1 (fun z => y.F (cycle x z))
  frame (x) : x ∈ scope I Ω → ∀ i j, StdBandR fun z => y.F (cycle x z) i j
  dot (x) : x ∈ scope I Ω → ‖y.mute.dot x - y.dot x‖ ≤ tol
  dF (x) : x ∈ scope I Ω → ‖labJac y.mute.dot x - labJac y.dot x‖ ≤ tol

variable {s : Screen} {I : Set 𝓡} {Ω : Set AsymptoticVector3} {y : Footage}

theorem Clear.Y (h : Clear s I Ω y) (x) (hx : x ∈ scope I Ω) :
    ‖y.mute.Y x - y.Y x‖ ≤ tol :=
  h.image.near x hx

theorem Clear.F (h : Clear s I Ω y) (x) (hx : x ∈ scope I Ω) :
    ‖y.mute.F x - y.F x‖ ≤ tol := by
  rw [h.mean x hx]
  exact h.jacobian.near x hx

/-- Symbolic claims for the vorticity. -/
structure Band (s : Screen) (η : AsymptoticVector3 × Ang → AsymptoticVector3) : Prop where
  resolve : Resolve s univ univ (still η)
  rates : Rates s univ univ (bill 875) (still η)
  size (x) : ‖η x‖ ≤ bill 877
  live (x) : η x ≠ 0 → s.A x.1 ≤ -0.9 ∨ s.B x.1 ≤ -0.9

/-- The two views: muted by averaging in the probe, very close
to the true view. Muted placement isn't required to have
determinant exactly one. -/
structure Mute (s : Screen) (I : Set 𝓡) (Ω : Set AsymptoticVector3)
    (y : Footage) (l : Stage) : Prop extends Clear s I Ω y where
  band : Band s l.η

theorem Mute.diff {l : Stage} (h : Mute s I Ω y l) (x) :
    ‖l.muted x - l.η x‖ ≤ tol :=
  h.band.resolve.near (0, x) ⟨trivial, trivial, trivial⟩

end

/-! ## Mask data -/

/-- Extra zone info beyond the Solver packet camera: raw marker.
This also allows taking collars larger than the camera ones for
assembling the chart. -/
structure Layer extends ChamberPackets.Nest where
  mark : R3 → ℝ

/-- A level is included between the marker thresholds −.3 and .3.
The transition can only hit `mark ≥ −.3`. -/
structure Layer.Ok (m : Layer) : Prop where
  smooth : ContDiff ℝ ∞ m.mark
  low {i} : i ∈ levels → {x | m.mark x ≤ -0.3} ⊆ m.zone i
  high {i} : i ∈ levels → m.zone i ⊆ {x | m.mark x ≤ 0.3}

/-- Flat camera data only. -/
structure Window where
  C : Layer
  A : Layer
  B : Layer
  W : Layer
  lane : ℝ → Lane
  K : Index → ℝ
  axis : Lane → R3 →L[ℝ] ℝ

def Window.camera (v : Window) (p : CostBounds)
    (e h : R3 → R3) (edge : R3 → ℝ) (r : ℝ) (w : Fin 6 → Weight) : Camera p where
  C := v.C.toNest
  A := v.A.toNest
  B := v.B.toNest
  W := v.W.toNest
  lanes := 7
  lane := v.lane
  K := v.K
  axis := v.axis
  e := e
  h := h
  edge := edge
  radius := r
  w := w

structure Window.Ok (v : Window) (p : CostBounds) : Prop where
  C : v.C.Ok
  A : v.A.Ok
  B : v.B.Ok
  W : v.W.Ok
  bound (x) : v.C.mark x ≤ 0.8 → ‖x‖ ≤ p.a 650
  cheap {i} : i ∈ levels → ∀ x, ‖fderiv ℝ (v.C.cut i) x‖ ≤ p.a 700.1
  flat (e h edge r w) : (v.camera p e h edge r w).FlatOk

structure Shows [Scale] (s : Screen) (v : RepresentativeSequence Window) : Prop where
  C : SMRep (fun i => (v i).C.mark ∘ WithLp.toLp 2) s.C
  A : SMRep (fun i => (v i).A.mark ∘ WithLp.toLp 2) s.A
  B : SMRep (fun i => (v i).B.mark ∘ WithLp.toLp 2) s.B
  W : SMRep (fun i => (v i).W.mark ∘ WithLp.toLp 2) (fun p : AsymptoticVector3 => s.W (p 2))
  lane {z₀ z} : Represents z₀ z → s.W z ≤ 0.8 → (Ev i, (v i).lane (z₀ i) = s.lane z)
  axis (d) {x₀ x} : VRep x₀ x → Represents (fun i => (v i).axis d (x₀ i)) (s.axis d ⬝ᵥ hor x)
  K (j) : Represents (fun i => (v i).K j) (s.K j)

/-! ## Imagery -/

/-- Raw spacetime footage, smooth before clamping. -/
structure Shot where
  Y : ℝ × World → R3
  dot : ℝ × World → R3
  η : World → R3

def Shot.view (y : Shot) (a b : ℝ) (Y Yt : ℝ → World → R3) : StaffView where
  y t x := y.Y (clip a b t, x)
  yt t x := y.dot (clip a b t, x)
  η := y.η
  Y := Y
  Yt := Yt

structure Shot.Ok (y : Shot) : Prop where
  smooth : ContDiff ℝ ∞ y.Y
  smooth_dot : ContDiff ℝ ∞ y.dot
  smooth_eta : ContDiff ℝ ∞ y.η
  time (t x) : HasDerivAt (fun r => y.Y (r, x)) (y.dot (t, x)) t
  closed (β) : coordDivergence (slice y.η β) = 0

/-- Raw world fields, pulling the label type from product space. -/
def fromArray (f : World → R3) (x : (Fin 3 → ℝ) × ChamberPackets.Ang) : Fin 3 → ℝ :=
  (f (WithLp.toLp 2 x.1, x.2)).ofLp

def fromSpaceTime (f : ℝ × World → R3) (x : ℝ × (Fin 3 → ℝ) × ChamberPackets.Ang) : Fin 3 → ℝ :=
  fromArray (fun z => f (x.1, z)) x.2

structure Portrays [Scale] (J : Set 𝓡) (U : Set AsymptoticVector3)
    (y : Footage) (η : AsymptoticVector3 × Ang → AsymptoticVector3)
      (w : RepresentativeSequence Shot) : Prop where
  Y : SMRepOn (fun i => fromSpaceTime (w i).Y) y.Y (scope J U)
  dot : SMRepOn (fun i => fromSpaceTime (w i).dot) y.dot (scope J U)
  η_flat : SMRep (fun i => fromArray (w i).η) η

/-! ## Assembling raw inputs -/

/-- Inventory of smooth raw materials. In particular
`u` is the shift and `lens` the registration data.
Aim the lens — set the readout modes — later. -/
structure Asset extends Window where
  full : Shot
  mute : Shot
  u : ℝ × World → R3
  lens : Entry.Lens

namespace Asset

def staff (v : Asset) (a b : ℝ) (Y Yt Yo Yot : ℝ → World → R3)
    (launch : R3 → R3) (R : ℝ → ℝ) : Staff where
  toStaffView := v.full.view a b Y Yt
  a := a
  b := b
  o := v.mute.view a b Yo Yot
  launch := launch
  R := R
  u t x := v.u (clip a b t, x)

/-- Attach the mode assignment. -/
def aim (v : Asset) (m : ℝ → AngIdx → ℤ) : Entry.Lens :=
  { v.lens with modes := m }

/-- Exact claims through all times; Slate usable with any endpoints.

In particular: angular localization and exact support conditions
on the vorticity; probe mode cutoffs; and quantitative control
of derivatives and modes. -/
structure Ok (v : Asset) (p : CostBounds) : Prop where
  window : v.toWindow.Ok p
  full : v.full.Ok
  mute : v.mute.Ok
  u : ContDiff ℝ ∞ v.u
  slate (a b Y Yt Yo Yot launch R e h edge r w) :
    (v.staff a b Y Yt Yo Yot launch R).Slate (v.camera p e h edge r w)
  frame (m e h edge r w) : (v.aim m).Frame (v.camera p e h edge r w)
  coated (m e h edge r w) : (v.aim m).Coated (v.camera p e h edge r w)

end Asset

/-! ## Realization -/

section
variable [Scale] [Params]

/-- Region of exact (mod rapid) alignment. Open? not required;
shrink the .7 threshold for a margin. -/
def lit (s : Screen) : Set AsymptoticVector3 := {p | s.C p ≤ 0.7}

structure LensFit (s : Screen) (l : Stage) (v : RepresentativeSequence Entry.Lens) : Prop where
  map {p} : p ∈ lit s → ∀ {P}, VRep P p →
    ∀ {X x}, VRep X x →
    VRep (fun i => (v i).L (P i 2) (X i)) (l.frame (p 2) *ᵥ x)
  origin {p} : p ∈ lit s → ∀ {P}, VRep P p →
    VRep (fun i => (v i).origin (P i)) (l.origin p)
  sample {p} : p ∈ lit s → ∀ {P}, VRep P p →
    VRep (fun i => (v i).sample (P i)) (l.sample p)

/-- Agreement of all the assets with the Col data:
exact claims eventually, and (smooth) representation. -/
structure Plays (s : Screen) (J : Set 𝓡) (y : Footage)
    (l : Stage) (v : RepresentativeSequence Asset) : Prop where
  ok : Ev i, (v i).Ok (bills i)
  window : Shows s (fun i => (v i).toWindow)
  full : Portrays J (lit s) y l.η (fun i => (v i).full)
  mute : Portrays J (lit s) y.mute l.muted (fun i => (v i).mute)
  u : SMRepOn (fun i => fromSpaceTime (v i).u) y.u (scope J (lit s))
  lens : LensFit s l (fun i => (v i).lens)

end

end PressureFeedback.VR

end

end OAI.MathematicalPhysics.NavierStokes
