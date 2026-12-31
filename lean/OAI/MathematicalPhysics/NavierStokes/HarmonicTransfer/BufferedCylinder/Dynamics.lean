module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayerExponents
public import OAI.Analysis.AsymptoticField.Vector
public import OAI.Analysis.AsymptoticField.SpatialIntegral.Definition
public import OAI.Analysis.AsymptoticField.Stress.Definition
public import OAI.Analysis.AsymptoticField.Signature.Sig.Schedule


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Signature
open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.AsymptoticField.Stress
open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.BufferedCylinder
open Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

section
variable [Scale] [Params]

/-! ## Input

Cylinder, probes (curve tests for restricted analyticity), instantaneous
control geometry, and straight data. Third spatial coordinate is axial.
-/

/-- Scale in powers of the packing cost D (`ds`, also used in the winding geometry). -/
abbrev dscale := ds

/-- Corresponding sharp norm (`de`). -/
abbrev dn := de

/-- Phase × space. -/
abbrev Pair := 𝓡 × AsymptoticVector3

/-- Geometry input: annulus size, depth and twist probe on a buffered cylinder. -/
structure Tube where
  /-- Fixed horizontal buffer. -/
  R : ℝ
  /-- Annulus radius (sharp norm). -/
  ell : 𝓡 → ℝ
  /-- Local depth cost, larger in the ends of the cylinder. -/
  charge : 𝓡 → ℝ
  /-- Spatial part of the twist probe. -/
  around : 𝓡 → AsymptoticVector3 → AsymptoticVector3

def radSq (x : AsymptoticVector3) : 𝓡 := hor x ⬝ᵥ hor x

def axial : Set 𝓡 := {s | ‖max (|s| - 1.5) 0‖ < 1}
def phases : Set 𝓡 := {δ | ‖δ‖ ≤ 1}

section
omit [Params]

lemma zero_phase : (0 : 𝓡) ∈ phases := by simp [phases]

lemma phases_open : IsOpen phases := by
  rw [show phases = Metric.closedBall 0 1 from ext (fun _ => by simp [phases])]
  exact IsUltrametricDist.isOpen_closedBall _ one_ne_zero

end

variable (T : Tube)

namespace Tube

abbrev radius (x : AsymptoticVector3) := T.ell (x 2)
abbrev depth (x : AsymptoticVector3) := T.charge (x 2)

/-- Buffered spatial domain. A sharp-open halo of a slightly larger fixed
cylinder; invariant by shifts of norm < 1. -/
def space : Set AsymptoticVector3 :=
  {x | (x 2 ∈ axial) ∧ ‖max (radSq x - (2 * fixed T.R)^2) 0‖ < 1}

def dom : Set Pair := phases ×ˢ T.space

/-- Allowed support cylinder (in the order, not sharp coordinates). -/
def support : Set AsymptoticVector3 := {x | |x 2| ≤ 1 ∧ radSq x ≤ (fixed T.R)^2}

/-- The annulus (defined using sharp norm, radius allowed to vary from plane to plane). -/
def annulus : Set AsymptoticVector3 := {x | x ∈ T.space ∧ ‖hor x‖ = T.radius x}
def marked : Set AsymptoticVector3 := T.support ∩ T.annulus

def ray (x : AsymptoticVector3) := deriv (fun z => T.around z x) 0

/-- Ray direction normalized to unit axial projection. -/
def tilt (x : AsymptoticVector3) := (T.ray x 2)⁻¹ • T.ray x

end Tube

/-- Probe of conormal regularity via a disc parameter `z`. In particular,
`twist` probes with a change of phase while moving in space
(by `Tube.around`); infinitesimally this combines a phase derivative
with a derivative along the tilted strand. -/
inductive Probe where
  /-- Tiny line shift. -/
  | tiny (v : Pair) (hv : ‖v‖ ≤ dn (-300))
  | phase
  | rotate
  | dilate
  | twist

def Probe.turn : Probe → 𝓡 → 𝓡 → 𝓡
  | .tiny v _, z, δ => δ + z * v.1
  | .phase, z, δ => δ + z * dscale (-1e-8)
  | .twist, z, δ => δ - z
  | _, _, δ => δ

def Probe.move (P : Probe) (z : 𝓡) (x : AsymptoticVector3) : AsymptoticVector3 := match P with
  | .tiny v _ => x + z • v.2
  | .phase => x
  | .rotate => O2.rotate z x
  | .dilate => x + (z * dscale (-1.001)) • inj2 (hor x)
  | .twist => T.around z x

/-- Probe motion of a point in phase × space. -/
def Probe.act (P : Probe) (z : 𝓡) (x : Pair) : Pair :=
  (P.turn z x.1, P.move T z x.2)

/-- Analytic along each probe, tested separately. -/
def Tube.Tame {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    (f : Pair → E) : Prop :=
  ∀ (P : Probe) (x : Pair), x ∈ T.dom → Disc (fun z => f (P.act T z x))

/-- Admissible cylinder and probes. Allows large depth, but only where the annulus is small. -/
structure Tube.Ready : Prop where
  large : 1 ≤ T.R
  ell_lb {s} : s ∈ axial → dn (-200) ≤ T.ell s
  ell_le {s} : s ∈ axial → T.ell s ≤ 1
  ell_eq {s t} : s ∈ axial → ‖t - s‖ < 1 → T.ell t = T.ell s

  charge_lb {s} : s ∈ axial → 1 ≤ T.charge s
  charge_le {s} : s ∈ axial → T.charge s ≤ dn 1.03
  charge_small {s} : s ∈ axial → dn (-30) < T.ell s → T.charge s ≤ dn 1e-9
  depth_eq (P : Probe) {x z} : x ∈ T.space → ‖z‖ < 1 → T.depth (P.move T z x) = T.depth x
  around_reg {z} : ‖z‖ < 1 → RegularOn (T.around z) T.space
  around_disc {x} : x ∈ T.space → Disc (fun z => T.around z x)
  around_zero {x} : x ∈ T.space → T.around 0 x = x
  around_lt {z x} : ‖z‖ < 1 → x ∈ T.space → ‖T.around z x - x‖ < 1
  around_sep {z x y} : ‖z‖ < 1 → x ∈ T.space → y ∈ T.space →
    ‖T.around z x - x - (T.around z y - y)‖ ≤ ‖z‖ * ‖x - y‖
  around_tri {z x y} : ‖z‖ < 1 → x ∈ T.space → y ∈ T.space → x 2 = y 2 →
    T.around z x 2 = T.around z y 2
  around_sym (g : O2) {z x} : ‖z‖ < 1 → x ∈ T.space →
    T.around z (g.act x) = g.act (T.around z x)
  ray_fast {x} : x ∈ T.space → (T.depth x)⁻¹ ≤ ‖T.ray x 2‖

  tilt_le {x} : x ∈ T.space → ‖hor (T.tilt x)‖ ≤ dn 1e-8 * ‖hor x‖

/-- An instantaneous instruction. There is no clock element here; the
dynamics in a control chart are integrated with respect to elapsed signed time. -/
structure Stage where
  /-- Control position. -/
  Y : Pair → AsymptoticVector3
  /-- Effective stress coefficient, includes modulation and small parameter. -/
  stress : 𝓡

namespace Stage
variable (s : Stage)

def column (i : Fin 3) (x : Pair) : AsymptoticVector3 :=
  dirDerivWithin univ (asymptoticUnitVec i) (fun y => s.Y (x.1, y)) x.2

/-- Sharp size of last column. -/
def stretch (x : Pair) := ‖s.column 2 x‖

/-- Square root of the stretch; horizontal directions scale like its reciprocal. -/
def width (x : Pair) := Real.sqrt (s.stretch x)

def dirs (x : AsymptoticVector3) : Set AsymptoticVector3 :=
    {v | ‖hor v‖ ≤ 1 ∧ ‖v 2‖ ≤ (T.depth x ^ 2)⁻¹}

/-- Instantaneous control geometry and smallness condition.
`pair` notably asks for exact pair-distance control along probes. -/
structure Good : Prop where
  stress_le : ‖s.stress‖ ≤ dn (-1e5)
  reg : RegularOn s.Y T.dom
  det {δ x} : δ ∈ phases → x ∈ T.space →
    (jacobianWithin univ (fun y => s.Y (δ, y)) x).det = 1
  sep {δ x y} : δ ∈ phases → x ∈ T.space → y ∈ T.space →
    ‖x - y‖ ≤ T.depth x ^ 2 * ‖s.Y (δ, x) - s.Y (δ, y)‖
  tame : T.Tame s.Y

  stretch_lb {x} : x ∈ T.dom → 1 ≤ s.stretch x
  stretch_le {x} : x ∈ T.dom → s.stretch x ≤ T.depth x.2
  jet {x} : x ∈ T.dom →
    JetBound (dirs T x.2) (fun y => s.Y (x.1, y)) x.2 1
  column_jet (i : Fin 3) {x} : x ∈ T.dom →
    JetBound (dirs T x.2) (fun y => s.column i (x.1, y))
      x.2 (if i = 2 then s.stretch x else (s.width x)⁻¹)
  pair (P : Probe) {z δ x y} : ‖z‖ < 1 → δ ∈ phases → x ∈ T.space → y ∈ T.space →
    ‖s.Y (P.act T z (δ, x)) - s.Y (P.act T z (δ, y))‖ =
      ‖s.Y (δ, x) - s.Y (δ, y)‖
  translate {δ x y v w} : δ ∈ phases → x ∈ T.space → y ∈ T.space →
    ‖v‖ < 1 → ‖w‖ < 1 → ‖v - w‖ ≤ dn (-0.1) * ‖x 2 - y 2‖ →
    ‖s.Y (δ, x + inj2 v) - s.Y (δ, y + inj2 w)‖ =
      ‖s.Y (δ, x) - s.Y (δ, y)‖

/-- Analytic parameter compatibility as needed in Picard solution
(in particular pair distances must be independent of parameter). -/
structure Plot (σ : 𝓡 → Stage) : Prop where
  stress : Disc (fun z => (σ z).stress)
  pos {x} : x ∈ T.dom → Disc (fun z => (σ z).Y x)
  pair {z δ x y} : ‖z‖ < 1 → δ ∈ phases → x ∈ T.space → y ∈ T.space →
    ‖(σ z).Y (δ, x) - (σ z).Y (δ, y)‖ = ‖(σ 0).Y (δ, x) - (σ 0).Y (δ, y)‖

structure Family {I : Type} {I₀ : ℕ → Type} [Model I I₀] (σ : I → Stage) (t : Set I) : Prop where
  stress : NearlyInternalOn (fun i => (σ i).stress) t
  pos : NearlyInternalOn (fun q => (σ q.1).Y q.2) (t ×ˢ T.dom)

end Stage

/-- Length in the negative norm bound; scale of the two test derivatives. -/
def weakRadius (x : AsymptoticVector3) := max (T.radius x) (dn (-0.8))

def weakLoss (x : AsymptoticVector3) (r : ℝ) := max 1 (weakRadius T x / r) ^ 2

def weakCost (x : AsymptoticVector3) (r : ℝ) := r ^ 3 * weakLoss T x r

/-- Weak -2 estimate used in the dynamics box. Tested on smooth atoms.
`a` is an amplitude, not its exponent. `w` only matters on `space`. -/
def Weak (a : ℝ) (w : AsymptoticVector3 → AsymptoticVector3) : Prop :=
  ∀ (x : AsymptoticVector3), x ∈ T.space → ∀ (r : ℝ), 0 < r → r ≤ dn (-1e-5) →
    ∀ φ : AsymptoticVector3 → AsymptoticVector3, Regular φ →
      Function.support φ ⊆ Metric.closedBall x r →
      (∀ y, JetBound (Metric.closedBall 0 (r * dn (-1e-5))) φ y 1) →
      ‖spaceIntegral (fun y => φ y ⬝ᵥ w y)‖ ≤ weakCost T x r * a

/-- Axisymmetric scalar signals for vorticity (coefficient multiplying
the angular field), stress weight and angular material tangent multiplier. -/
structure Straight where
  b : AsymptoticVector3 → 𝓡
  a : AsymptoticVector3 → 𝓡
  g : AsymptoticVector3 → 𝓡

structure Nice (f : AsymptoticVector3 → 𝓡) : Prop where
  reg : Regular f
  support : Function.support f ⊆ T.marked
  bound (x) : ‖f x‖ ≤ dn 1e-22
  sym (h : O2) (x) : f (h.act x) = f x
  tame : T.Tame (fun x => f x.2)

/-- Input conditions in particular requiring second-order cancellation. -/
structure Straight.Good (s : Straight) : Prop where
  b : Nice T s.b
  a : Nice T s.a
  g : Nice T s.g
  guard (x) : ‖s.g x‖ ≤ 1
  one (x) : s.a x ≠ 0 → s.g x = 1
  weak : Weak T (dn (-1.79)) (fun x => s.b x • O2.spin x)

/-- Parameter compatibility of straight data. -/
structure Straight.Plot (s : 𝓡 → Straight) : Prop where
  b (x) : Disc (fun z => (s z).b x)
  a (x) : Disc (fun z => (s z).a x)
  g (x) : Disc (fun z => (s z).g x)

/-! ## Box -/

/-- Values in the state:
* horizontal shift of each axial slice
* displacement to original parcel label
* vorticity
* material tangent
* square-root weight for stress
-/
abbrev Voxel := (AsymptoticVector2 × AsymptoticVector3) × AsymptoticVector3 × AsymptoticVector3 × 𝓡
abbrev State := Pair → Voxel

fast_space 𝓡 Voxel

/-- Initial state built from the straight data. -/
def Straight.initial (s : Straight) : State := fun x =>
  ((0, 0), s.b x.2 • O2.spin x.2, s.g x.2 • O2.spin x.2, s.a x.2)

namespace Voxel

open ContinuousLinearMap

def shift : Voxel →L[𝓡] AsymptoticVector2 := (fst ..).comp (fst ..)
def disp : Voxel →L[𝓡] AsymptoticVector3 := (snd ..).comp (fst ..)
def vort : Voxel →L[𝓡] AsymptoticVector3 := (fst ..).comp (snd ..)
def tangent : Voxel →L[𝓡] AsymptoticVector3 := (fst ..).comp ((snd ..).comp (snd ..))
def weight : Voxel →L[𝓡] 𝓡 := (snd ..).comp ((snd ..).comp (snd ..))

end Voxel

open Voxel

/-- Component along horizontal dilations, in the tilted frame. -/
def normal (x v : AsymptoticVector3) : 𝓡 :=
  hor x ⬝ᵥ hor (v - v 2 • T.tilt x) / radSq x

/-- Qualitative conditions in the Picard box. `axis` asks for translation
constant on each horizontal slice. -/
structure Admissible (s : Straight) (X : State) : Prop where
  reg : RegularOn X T.dom
  tame : T.Tame X
  axis {δ x y} : δ ∈ phases → x ∈ T.space → y ∈ T.space → x 2 = y 2 →
    shift (X (δ, x)) = shift (X (δ, y))
  support {x} : x ∈ T.dom → x.2 ∉ T.marked → (X x).2 = 0
  guard {x} : x ∈ T.dom → weight (X x) ≠ 0 → s.g x.2 = 1
  div_vort {δ x} : δ ∈ phases → x ∈ T.space →
    cdiv univ (fun y => vort (X (δ, y))) x = 0
  div_tangent {δ x} : δ ∈ phases → x ∈ T.space →
    cdiv univ (fun y => tangent (X (δ, y))) x = 0

def Tube.depthCost (x : AsymptoticVector3) := T.depth x * Real.sqrt (T.depth x)

/-- Thin-vector conditions on deviations from straight. -/
structure Narrow (x v : AsymptoticVector3) : Prop where
  size : ‖v‖ ≤ T.radius x * dn (-0.04)
  vert : ‖v 2‖ ≤ T.radius x * dn (-0.04) / T.depthCost x
  normal : ‖normal T x v‖ ≤ dn (-0.4)

/-- Picard box for the *difference* from straight. -/
structure Box (s : Straight) (X : State) : Prop extends Admissible T s X where
  shift {x} : x ∈ T.dom → ‖shift (X x)‖ ≤ dn (-1.2)
  disp {x} : x ∈ T.dom → ‖disp (X x)‖ ≤ dn (-0.04)
  weight {x} : x ∈ T.dom → ‖weight (X x)‖ ≤ dn (-0.04)
  weak {δ} : δ ∈ phases → Weak T (dn (-1.75)) (fun x => vort (X (δ, x)))
  vort {x} : x ∈ T.dom → Narrow T x.2 (vort (X x))
  tangent {x} : x ∈ T.dom → Narrow T x.2 (tangent (X x))

/-- Good instantaneous state, including its context. -/
structure State.Good (s : Straight) (X : State) : Prop where
  ready : T.Ready
  straight : s.Good T
  box : Box T s (X - s.initial)

/-! ## Equations -/

/-- Snapshot at a given phase. -/
structure Frame where
  tube : Tube
  stage : Stage
  state : State
  phase : 𝓡

namespace Frame
variable (f : Frame)

def C (x : AsymptoticVector3) := shift (f.state (f.phase, x))
def label (x : AsymptoticVector3) := x + disp (f.state (f.phase, x))
def w (x : AsymptoticVector3) := vort (f.state (f.phase, x))
def m (x : AsymptoticVector3) := tangent (f.state (f.phase, x))
def a (x : AsymptoticVector3) := weight (f.state (f.phase, x))

def shiftX (x : AsymptoticVector3) := x + inj2 (f.C x)

/-- Current chart. -/
def S (x : AsymptoticVector3) := f.stage.Y (f.phase, f.shiftX x)
def J := jacobianWithin univ f.S

/-- Physical fields at `S`. -/
def payload : Raw := fun x => (f.J x *ᵥ f.w x, f.J x *ᵥ f.m x, f.a x)

/-- Physical fields (extended by zero). -/
def raw : Raw :=
  (f.S '' f.tube.space).indicator (f.payload ∘ Function.invFunOn f.S f.tube.space)

/-- Induced velocity pulled back. -/
def U (x : AsymptoticVector3) := (f.J x)⁻¹ *ᵥ (f.raw.b (f.S x))

/-- Recentering rate. -/
def drift (x : AsymptoticVector3) := hor (f.U (mk3 0 (x 2)))

/-- Removed velocity in moving frame. -/
def u (x : AsymptoticVector3) := f.U x - inj2 (f.drift x)

/-- Force (pulled back as 1-form). -/
def force (x : AsymptoticVector3) := (f.J x)ᵀ *ᵥ
  ((f.a x) ^ 2 • dirDerivWithin univ (f.m x) (fun y => Raw.dir (f.payload.W y)) x)

/-- RHS of dynamics. -/
def rhs (x : AsymptoticVector3) : Voxel :=
  ((f.drift x, -dirDerivWithin univ (f.u x) f.label x),
   ccurl univ (fun y => (f.u y ⨯₃ f.w y) + f.stage.stress • f.force y) x,
   ccurl univ (fun y => f.u y ⨯₃ f.m y) x,
   -dirDerivWithin univ (f.u x) f.a x)

/-- Combined hypotheses for a snapshot. -/
structure Good (s : Straight) : Prop where
  state : State.Good f.tube s f.state
  stage : f.stage.Good f.tube
  phase : f.phase ∈ phases

end Frame

/-- Evaluate dynamics. `X` is the total state including straight. -/
def rhs (σ : Stage) (X : State) : State := fun x =>
  Frame.rhs ⟨T, σ, X, x.1⟩ x.2

/-- Action on state values: vorticity and material tangent are axial vectors. -/
def Voxel.orient (g : O2) : Voxel →L[𝓡] Voxel :=
  ((g.act2.comp shift).prod (g.act.comp disp)).prod
    ((g.sign • g.act.comp vort).prod
      ((g.sign • g.act.comp tangent).prod weight))

omit [Params] in
theorem Voxel.orient_apply (g : O2) (v : Voxel) : orient g v =
    ((g.act2 (shift v), g.act (disp v)), g.sign • g.act (vort v),
     g.sign • g.act (tangent v), weight v) :=
  rfl

/-- Action on states. -/
def State.orient (g : O2) (X : State) : State := fun x =>
  Voxel.orient g (X (x.1, g⁻¹.act x.2))

/-- Change orientation. -/
def Stage.orient (g : O2) (σ : Stage) : Stage where
  Y x := g.act (σ.Y (x.1, g⁻¹.act x.2))
  stress := σ.stress

/-! ## Physical fields -/

namespace Frame
variable (f : Frame)

def orient (g : O2) : Frame where
  tube := f.tube
  stage := f.stage.orient g
  state := f.state.orient g
  phase := f.phase

def width (x : AsymptoticVector3) := f.stage.width (f.phase, x)

/-- Consequences of frame goodness for physical fields. -/
structure Bounds : Prop where
  bij_shiftX : BijOn f.shiftX f.tube.space f.tube.space
  reg_S : RegularOn f.S f.tube.space
  inj_S : InjOn f.S f.tube.space
  norm_S {x} : x ∈ f.tube.space → ‖f.S x‖ ≤ 1
  det {x} : x ∈ f.tube.space → (f.J x).det = 1
  norm_J {x} : x ∈ f.tube.space → ‖f.J x‖ ≤ dn 1.03
  norm_inv {x} : x ∈ f.tube.space → ‖(f.J x)⁻¹‖ ≤ dn 0.515
  raw_S {x} : x ∈ f.tube.space → f.raw (f.S x) = f.payload x

  window : f.raw.Window (dn 500)
  support : Function.support f.raw ⊆ f.S '' f.tube.marked
  norm_ω {x} : x ∈ f.tube.space →
    ‖f.raw.ω (f.S x)‖ ≤ f.tube.radius x * dn 1e-22 / f.width x
  norm_W {x} : x ∈ f.tube.space →
    ‖f.raw.W (f.S x)‖ ≤ f.tube.radius x / f.width x
  norm_W_eq {x} : x ∈ f.tube.space → f.a x ≠ 0 →
    ‖f.raw.W (f.S x)‖ = f.tube.radius x / f.width x
  div_W (x) : cdiv univ f.raw.W x = 0

  reg_u : RegularOn f.u f.tube.space
  div_u {x} : x ∈ f.tube.space → cdiv univ f.u x = 0
  norm_u {x} : x ∈ f.tube.space → ‖f.u x‖ ≤ dn (-0.6)

  force_eq {x} : x ∈ f.tube.space →
    f.force x = (f.J x)ᵀ *ᵥ f.raw.force (f.S x)

  norm_b (y) : ‖f.raw.b y‖ ≤ dn (-0.88)
  tiny {x} : x ∈ f.tube.space → f.tube.radius x ≤ dn (-30) →
    max ‖f.raw.b (f.S x)‖ ‖jacobianWithin univ f.raw.b (f.S x)‖ ≤ dn (-1.73)
  exterior {y} : y ∉ f.S '' f.tube.space →
    max ‖f.raw.b y‖ ‖jacobianWithin univ f.raw.b y‖ ≤ dn (-1.73)

/-- Curve through slices analytic in moving coordinates. -/
structure Plot (g : 𝓡 → Frame) : Prop where
  radius {z} : ‖z‖ < 1 → (g z).tube.R = T.R
  good {z} : ‖z‖ < 1 → ∃ s, (g z).Good s
  state {x} : x ∈ T.space → Disc (fun z => (g z).state ((g z).phase, x))
  pos {x} : x ∈ T.space → Disc (fun z => (g z).stage.Y ((g z).phase, x))

/-- Regular family of slices. -/
structure Family (g : 𝓡 → Frame) (D : Set 𝓡) : Prop where
  radius {i} : i ∈ D → (g i).tube.R = T.R
  good {i} : i ∈ D → ∃ s, (g i).Good s
  state : RegularOn (fun x => (g x.1).state ((g x.1).phase, x.2)) (D ×ˢ T.space)
  pos : RegularOn (fun x => (g x.1).stage.Y ((g x.1).phase, x.2)) (D ×ˢ T.space)

end Frame

/-! ## Evolution -/

/-- Instructions for driving the dynamics over time. -/
structure Drive where
  stage : 𝓡 → Stage
  clock : 𝓡 → 𝓡

namespace Drive

def affine (p : Drive) (a d : 𝓡) : Drive where
  stage t := p.stage (a + t*d)
  clock t := d * p.clock (a + t*d)

def orient (p : Drive) (g : O2) : Drive where
  stage t := (p.stage t).orient g
  clock := p.clock

/-- Agreement of instructions at given times. -/
structure Match (p : Drive) (a : 𝓡) (q : Drive) (b : 𝓡) : Prop where
  pos : EqOn (p.stage a).Y (q.stage b).Y T.dom
  stress : (p.stage a).stress = (q.stage b).stress
  clock : p.clock a = q.clock b

structure Good (p : Drive) (k : Set 𝓡) : Prop where
  good {t} : t ∈ k → (p.stage t).Good T
  family : Stage.Family T p.stage k
  clock : NearlyInternalOn p.clock k
  small {t} : t ∈ k → ‖p.clock t‖ ≤ dn 0.001

end Drive

/-- Solving the driven evolution (total state, not deviation). -/
structure Tracks (s : Straight) (p : Drive) (k : Set 𝓡) (X : 𝓡 → State) : Prop where
  state {t} : t ∈ k → State.Good T s (X t)
  ni : NearlyInternalOn (fun x => X x.1 x.2) (k ×ˢ T.dom)
  deriv {t x} : t ∈ k → x ∈ T.dom →
    HasDerivWithinAt (fun t => X t x) (p.clock t • rhs T (p.stage t) (X t) x) k t

/-- RHS for the deviation. -/
def Drive.op (s : Straight) (p : Drive) (t : 𝓡) (d : State) : State :=
  p.clock t • rhs T (p.stage t) (d + s.initial)

/-- Solve with prescribed state `A` at `a`. -/
def Drive.follow (s : Straight) (p : Drive) (a : 𝓡) (A : State) (t : 𝓡) : State :=
  Sig.solve (fun u => p.op T s (a + u)) (A - s.initial) (t - a) + s.initial

/-- Interval of sharp length ≤ 1. -/
structure Short (k : Set 𝓡) : Prop where
  conn : k.OrdConnected
  small {a b} : a ∈ k → b ∈ k → ‖a - b‖ ≤ 1

/-- Agrees with instructions prescribed by a schedule, two legs each pair.
Sub-times are normalized but clocks are NOT rescaled. -/
structure Replays (r : Sig.Schedule) (F R p : Drive) : Prop where
  first : ∀ i ∈ r.idx, ∀ t ∈ Icc 0 1,
    p.Match T (r.t i + t * r.L⁻¹) (F.orient (r.g i)) t
  second : ∀ i ∈ r.idx, i ≠ r.n-1 → ∀ t ∈ Icc 0 1,
    p.Match T (r.t i + r.L⁻¹ + t * (r.w i * r.L⁻¹)) (R.orient (r.g i)) t

/-- Analyticity over local time increments at one scale. -/
structure Drive.Fluent (p : Drive) (k : Set 𝓡) (R : ℝ) : Prop where
  pos : 0 < R
  mem {t d} : t ∈ k → ‖d‖ < R → t + d ∈ k
  stage {t d} : t ∈ k → ‖d‖ ≤ R → Stage.Plot T (fun z => p.stage (t + z*d))
  clock {t d} : t ∈ k → ‖d‖ ≤ R → Disc (fun z => p.clock (t + z*d))

end

/-! ## Main interfaces -/

/-- Instantaneous estimates and structural properties of the RHS. -/
class DynamicAPI [Scale] [Params] : Prop where
  localBox {T s} : T.Ready → s.Good T → Sig.LocalBox T.dom (Box T s)
  boxBound {T s} : T.Ready → s.Good T → Sig.BoxBound T.dom (Box T s) 1

  initial_admissible {T s} : T.Ready → s.Good T → Admissible T s s.initial
  plot_initial {T : Tube} {s : 𝓡 → Straight} :
    Straight.Plot s → Sig.Plot T.dom (fun z => (s z).initial)

  small_rhs {T s X σ} : State.Good T s X → σ.Good T →
    Box T s (dscale 0.002 • rhs T σ X)

  ni_rhs {T s} {I : Type} {I₀ : ℕ → Type} [Model I I₀] {k : Set I} {X : I → State} {σ}
    (h : ∀ i ∈ k, State.Good T s (X i)) (g : ∀ i ∈ k, (σ i).Good T)
    (n : NearlyInternalOn (fun x => X x.1 x.2) (k ×ˢ T.dom)) (f : Stage.Family T σ k) :
    NearlyInternalOn (fun x => rhs T (σ x.1) (X x.1) x.2) (k ×ˢ T.dom)

  plot_rhs {T₀ : Tube} {T : 𝓡 → Tube} {s : 𝓡 → Straight} {X σ}
    (e : ∀ z, ‖z‖ < 1 → (T z).R = T₀.R)
    (h : ∀ z, ‖z‖ < 1 → State.Good (T z) (s z) (X z))
    (g : ∀ z, ‖z‖ < 1 → (σ z).Good (T z))
    (p : Sig.Plot T₀.dom X) (q : Stage.Plot T₀ σ) :
    Sig.Plot T₀.dom (fun z => rhs (T z) (σ z) (X z))

  congr_rhs {T s σ X σ' X'} : State.Good T s X → σ.Good T →
    EqOn X X' T.dom → EqOn σ.Y σ'.Y T.dom → σ.stress = σ'.stress →
    EqOn (rhs T σ X) (rhs T σ' X') T.dom

  orient_stage {T : Tube} {σ : Stage} : T.Ready → σ.Good T → ∀ g, (σ.orient g).Good T

  plot_turn {T : Tube} {σ : Stage} : T.Ready → σ.Good T →
    Stage.Plot T (fun z => σ.orient (.proper z))
  orient_box {T s X} : T.Ready → s.Good T → Box T s X → ∀ g, Box T s (X.orient g)
  orient_initial {T : Tube} {s : Straight} : s.Good T → ∀ g, s.initial.orient g = s.initial
  orient_rhs {T s σ X} : State.Good T s X → σ.Good T → ∀ g,
    EqOn (rhs T (σ.orient g) (X.orient g)) ((rhs T σ X).orient g) T.dom

export DynamicAPI (localBox boxBound initial_admissible plot_initial small_rhs ni_rhs plot_rhs
  congr_rhs orient_stage plot_turn orient_box orient_initial orient_rhs)

class DynamicTheory : Prop where
  api [Scale] [Params] [FarApart] : DynamicAPI

attribute [instance] DynamicTheory.api

/-- Snapshot bounds, regularity in families, symmetry and analytic dependence. -/
class PhysicalAPI [Scale] [Params] : Prop where
  bounds {f : Frame} {s} : f.Good s → f.Bounds

  reg_family {T f D} (o : IsOpen D) (h : Frame.Family T f D) :
    RegularOn (fun x => (f x.1).S x.2) (D ×ˢ T.space) ∧
    RegularOn (fun x => (f x.1).raw x.2) (D ×ˢ univ)

  orient_raw {f : Frame} {s} (h : f.Good s) (g : O2) (y) :
    (f.orient g).raw (g.act y) =
      (g.sign • g.act (f.raw.ω y), g.sign • g.act (f.raw.W y), f.raw.a y)

  plot_far {T f} (h : Frame.Plot T f) {y} (hy : 1 < ‖y‖) :
    Disc (fun z => (f z).raw.b y)
  plot_raw_small {T f} (h : Frame.Plot T f) {d} (hd : ‖d‖ ≤ dn (-501)) (y) :
    Disc (fun z => (f (z*d)).raw y)

export PhysicalAPI (bounds reg_family orient_raw plot_far plot_raw_small)

class PhysicalTheory : Prop where
  api [Scale] [Params] [FarApart] : PhysicalAPI

attribute [instance] PhysicalTheory.api

/-- Solution on short time intervals, including affine time changes,
endpoint symmetry and dependence on parameters. -/
class DriveAPI [Scale] [Params] : Prop where
  tracks_follow {T : Tube} {s k} {p : Drive} (hk : Short k) (h : p.Good T k)
    {a A} (ha : a ∈ k) (hA : State.Good T s A) :
    Tracks T s p k (p.follow T s a A) ∧ EqOn (p.follow T s a A a) A T.dom

  unique_tracks {T : Tube} {s k} {p : Drive} (hk : Short k) (h : p.Good T k)
    {X Y} (hX : Tracks T s p k X) (hY : Tracks T s p k Y)
    {a} (ha : a ∈ k) (e : EqOn (X a) (Y a) T.dom) :
    ∀ t ∈ k, EqOn (X t) (Y t) T.dom

  tracks_orient {T : Tube} {s k} {p : Drive} (h : p.Good T k)
    {X} (hX : Tracks T s p k X) (g : O2) :
    Tracks T s (p.orient g) k (fun t => (X t).orient g)

  tracks_match {T : Tube} {s k} {p q : Drive} (h : p.Good T k)
    {X} (hX : Tracks T s p k X) (e : ∀ t ∈ k, p.Match T t q t) :
    Tracks T s q k X

  tracks_affine {T : Tube} {s k l p X} (hX : Tracks T s p k X)
    {a d} (m : MapsTo (fun t => a + t*d) l k) :
    Tracks T s (p.affine a d) l (fun t => X (a + t*d))

  good_affine {T : Tube} {k l} {p : Drive} (h : p.Good T k)
    {a d} (m : MapsTo (fun t => a + t*d) l k) (hd : ‖d‖ ≤ 1) :
    (p.affine a d).Good T l

  good_orient {T : Tube} {k} {p : Drive} (r : T.Ready) (h : p.Good T k) (g : O2) :
    (p.orient g).Good T k

  /-- If tracks from a symmetric initial state replay the schedule,
  the endpoint is symmetric as well, exactly. -/
  symmetric_finish {T : Tube} {s} {p F R : Drive} {r : Sig.Schedule}
    (hs : r.symm) (hn : ‖r.n‖ < dn 0.001)
    (h : p.Good T (Icc 0 1)) (hF : F.Good T (Icc 0 1)) (hR : R.Good T (Icc 0 1))
    (e : Replays T r F R p)
    {X} (hX : Tracks T s p (Icc 0 1) X)
    (g : O2) (start : EqOn ((X 0).orient g) (X 0) T.dom) :
    EqOn ((X 1).orient g) (X 1) T.dom

  plot_tracks {T₀ : Tube} {T : 𝓡 → Tube} {s : 𝓡 → Straight} {k}
    {p : 𝓡 → Drive} {X : 𝓡 → 𝓡 → State}
    (e : ∀ z, ‖z‖ < 1 → (T z).R = T₀.R)
    (hk : Short k)
    (h : ∀ z, ‖z‖ < 1 → (p z).Good (T z) k)
    (hX : ∀ z, ‖z‖ < 1 → Tracks (T z) (s z) (p z) k (X z))
    (ps : Straight.Plot s)
    (stage : ∀ t ∈ k, Stage.Plot T₀ (fun z => (p z).stage t))
    (clock : ∀ t ∈ k, Disc (fun z => (p z).clock t))
    {a} (ha : a ∈ k) (pa : Sig.Plot T₀.dom (fun z => X z a)) :
    ∀ t ∈ k, Sig.Plot T₀.dom (fun z => X z t)

  plot_time {T : Tube} {s k} {p : Drive} (hk : Short k) (h : p.Good T k)
    {X} (hX : Tracks T s p k X)
    {R} (hf : p.Fluent T k R) {t d} (ht : t ∈ k) (hd : ‖d‖ ≤ R) :
    Sig.Plot T.dom (fun z => X (t + z*d))

  reg_tracks {T : Tube} {s k} {p : Drive} (hk : Short k) (h : p.Good T k)
    {X} (hX : Tracks T s p k X)
    {R} (hf : p.Fluent T k R) :
    RegularOn (fun x => X x.1 x.2) (k ×ˢ T.dom)

export DriveAPI (tracks_follow unique_tracks tracks_orient tracks_match tracks_affine
  good_affine good_orient symmetric_finish plot_tracks plot_time reg_tracks)

class DriveTheory : Prop where
  api [Scale] [Params] [FarApart] : DriveAPI

attribute [instance] DriveTheory.api

end HarmonicTransfer.BufferedCylinder

end

end OAI.MathematicalPhysics.NavierStokes
