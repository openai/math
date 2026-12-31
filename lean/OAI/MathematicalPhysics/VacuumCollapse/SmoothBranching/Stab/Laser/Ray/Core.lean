module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.WaveJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Sky
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabPortControlNode
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# Laser rays

We shoot both half cones from the axis of each ordinary port (node),
in the *base* shrinking-chamber metric. This is all ordinary geometry.

## Coordinates and sign conventions

* Station time `τ`, increasing into the future.
* At each node, a local chart adapted to the orthonormal frame on its
  timelike axis; time `t` of this chart is proper time along this axis,
  and slice changes `t ↔ τ` are increasing.
* Ray label `(s, a)`: proper time of the vertex on the axis, and two
  sky coordinates of the ray at the vertex. `d = skyDir a` is the
  spatial part of its null direction, pointing into the **future**,
  in the frame at the vertex (both halves use this convention).
* A **lane** follows one half of this cone construction, using only
  labels in a small ball about the central ray; both axes and edges
  excluded (an open domain).
* Fundamental nodes (in a framed fleet: in the base cell); an echo `k` moves them by `k P`.
  We use `place`, `On`, `dia`, etc., directly for the fundamental nodes.
* Eikonal phase `s` (in particular zero on the central ray); its gradient
  raises to a **past** null vector. At a point `(t, x)` in local coordinates
  its leading terms are `t - σ r` where `r = rad x`, `σ = 1` on the
  outgoing half and `σ = -1` on the incoming half.

## Domains

We use **diamonds** in the local chart for a whole neighborhood of each
interaction. Importantly, the phases for both signs are available in
*all* directions here, the axis is a coordinate face (polar blow-up),
and the diamonds contain ray segments back to the axis.

## Organization

The data parsed from a `Fleet` are explicit (except within each diamond).
The statements below certify them and serve as the interface to the many
wave constructions.

* `Geometry` is common to all: in particular, packets separate even with
  all echoes included.
* `Full`: in the whole chamber, at finite regularity order.
* `Core`: on a wedge region D at infinite order, including the flux and
  its matching.

References: Hk, Hl; [V] K1–4; for the emission density [V] I1.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions

open _root_.Set _root_.Filter Bichar Port
open scoped Topology _root_.ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

inductive Half
  | out
  | back
deriving DecidableEq, Inhabited

def Half.sign : Half → ℝ
  | .out => 1
  | .back => -1

/-- Lane label `(s, a)`. -/
abbrev Label := ℝ × V 2

def Label.pack (l : Label) (τ : ℝ) : V 4 := tx τ (tx l.1 l.2)
def Label.unpack (y : V 4) : Label := (sp y 0, sp (sp y))

def dia (T : ℝ) : Set (V 4) := {y | |y 0| + 2 * rad (sp y) < T}

/-- Signed polar variables (time, signed radius, direction). Used for
point coordinates as well as ray coordinates between vertex and point.
Directions may be nonunit; we normalize with `dir`. -/
abbrev Pnt := ℝ × ℝ × V 3

abbrev Pnt.t (p : Pnt) := p.1
abbrev Pnt.r (p : Pnt) := p.2.1
abbrev Pnt.u (p : Pnt) := p.2.2

def Pnt.normal (p : Pnt) : Pnt := (p.t, p.r, dir p.u)
def Pnt.point (p : Pnt) : V 4 := tx p.t (p.r • dir p.u)

def Label.pnt (l : Label) (r : ℝ) : Pnt := (l.1, r, skyDir l.2)

def signed (h : Half) (y : V 4) : Pnt :=
  (y 0, h.sign * rad (sp y), h.sign • dir (sp y))

/-- Diamond cone charts. Face extensions included for convenience.
In launch and route, signed radius is unchanged. -/
structure Fan where
  launch : Pnt → Pnt
  route : Pnt → Pnt
  k : Pnt → V 4
  hes : Pnt → WJ.Hess ℝ
  factor : Pnt → ℝ
  phaseRem : Pnt → ℝ
  boxRem : Pnt → ℝ

/-- Fundamental cells are indexed by `Fin n`. -/
structure Fleet (n : ℕ) where
  g : Met
  P : ℝ
  /-- Outer radius in I, with room to spare. -/
  radI : ℝ
  node : Fin n → Node
  /-- Length scale of the diamonds. -/
  L : ℝ
  /-- Scale for lane labels. -/
  width : ℝ
  cone : Fin n → Fan

namespace Fleet

variable {n : ℕ} (f : Fleet n) (i : Fin n)

def step (k : ℤ) : V 4 := tx (k * f.P) 0

def field : Set (V 4) := {x | rad (sp x) < f.radI}

def chart : V 4 → V 4 := Node.place f.g (f.node i)
def center : ℝ → V 4 := Node.center f.g (f.node i)

def clock : ℝ → ℝ := Node.stamp f.g (f.node i)

/-- At this time the rays leave the hole (in their half-ray orientation). -/
def cut (h : Half) : ℝ := f.clock i (h.sign * f.L)

/-- Overlap time for matching via transport, outside the hole. -/
def seam (h : Half) : ℝ := f.clock i (h.sign * (2 * f.L))

def diamond (T : ℝ) : Set (V 4) := f.chart i '' dia T

def hole : Set (V 4) :=
  f.chart i '' {y | |y 0| ≤ f.L ∧ rad (sp y) ≤ 2 * f.L}

def exterior : Set (V 4) :=
  {x | ∀ i k, x - f.step k ∉ f.hole i}

def size (l : Label) : ℝ := (l.1 ^ 2 + rad l.2 ^ 2) / f.width ^ 2
def labels : Set Label := {l | f.size l < 16}

/-- Sky at launch. -/
def sky : Label → Sky := Node.spot f.g (f.node i)

/-- Sky at time `τ`. -/
def fly (l : Label) (τ : ℝ) : Sky := (f.sky i l).atTime f.g τ

def place (l : Label) (τ : ℝ) : V 4 := (f.fly i l τ).1

def map (y : V 4) : V 4 := f.place i (Label.unpack y) (y 0)

/-- Ray coordinate membership: full intervening segment in the field,
label and side. Vertex excluded. -/
structure Pass (h : Half) (l : Label) (τ : ℝ) : Prop where
  small : l ∈ f.labels
  through : Through f.g f.field (f.sky i l).t (f.sky i l).phase τ
  side : 0 < h.sign * (τ - (f.sky i l).t)

/-- Event corresponds to a point of the ray; like `Pass`, fundamental. -/
structure On (h : Half) (l : Label) (x : V 4) : Prop extends f.Pass i h l (x 0) where
  eq : f.place i l (x 0) = x

def Echo (k : ℤ) (h : Half) (l : Label) (x : V 4) : Prop :=
  f.On i h l (x - f.step k)

def lanes : Set (V 4) := {x | ∃ i k h l, f.Echo i k h l x}

/-- Inverse label on the lanes, defined assuming unique coverage by the echoes. -/
def label (x : V 4) : Label := Classical.epsilon fun l => ∃ i k h, f.Echo i k h l x

def inv (x : V 4) : V 4 := (f.label x).pack (x 0)

def phase (x : V 4) : ℝ := (f.label x).1

def k : V 4 → V 4 := grad f.phase

def nullVec (x : V 4) : V 4 := -((f.g x)⁻¹ *ᵥ f.k x)

def velocity (x : V 4) : V 4 := (f.nullVec x 0)⁻¹ • f.nullVec x

def toChart : V 4 → V 4 := Node.locate f.g (f.node i)

def polar (T : ℝ) : Set Pnt :=
  {p | |p.t| + 2 * |p.r| < T ∧ p.u ≠ 0}

def spokes : Set Pnt :=
  {q | |q.t| < 16 * f.L ∧ |q.r| < 8 * f.L ∧ q.u ≠ 0}

/-- Eikonal phase in the diamond, off-axis. -/
def φ (h : Half) (x : V 4) : ℝ :=
  ((f.cone i).launch (signed h (f.toChart i x))).t

def image (p : Pnt) : V 4 := f.chart i p.point

def aim (q : Pnt) : Sky :=
  (f.center i q.t, Node.momentum f.g (f.node i) q.t (dir q.u))

def ℓ (p : Pnt) : V 4 := -((f.g (f.image i p))⁻¹ *ᵥ (f.cone i).k p)

def maxT : ℝ := 16 * f.L

local notation "B" => f.maxT
local notation "C" => f.cone i

/-- The cone charts on both sides of the axis are smoothly joined in signed
radius. `launch` reads vertex-label coordinates `(s,r,d)` from point polar
coordinates `(t,r,u)`; `route` is its inverse, following the ray through the
face and parameterized by signed radius (unchanged in these operations).
Coordinates are `Pnt` on both sides; nonunit directions allowed as input
(automatic normalization). Besides the eikonal and matching, we give
the leading terms relevant to polar transport at the face. -/
structure FanOK : Prop where
  route_cd {q} (h : q ∈ f.spokes) : ContDiffAt ℝ ∞ (C).route q
  route_normal {q} (h : q ∈ f.spokes) : (C).route q.normal = (C).route q
  route_face {q} (h : q ∈ f.spokes) : q.r = 0 → (C).route q = q.normal
  route_r {q} (h : q ∈ f.spokes) : ((C).route q).r = q.r
  route_u {q} (h : q ∈ f.spokes) : rad ((C).route q).u = 1
  route_speed {q} (h : q ∈ f.spokes) :
    deriv (fun r => ((C).route (q.t, r, q.u)).t) q.r ∈ Ioo 0.95 1.05
  launch_cd {p} (h : p ∈ polar B) : ContDiffAt ℝ ∞ (C).launch p
  launch_normal {p} (h : p ∈ polar B) : (C).launch p.normal = (C).launch p
  launch_face {p} (h : p ∈ polar B) : p.r = 0 → (C).launch p = p.normal
  launch_r {p} (h : p ∈ polar B) : ((C).launch p).r = p.r
  launch_u {p} (h : p ∈ polar B) : rad ((C).launch p).u = 1
  dir_close {p} (h : p ∈ polar B) : rad (((C).launch p).u - dir p.u) < 0.01
  launch_mem {p} (h : p ∈ polar B) : (C).launch p ∈ f.spokes
  route_launch {p} (h : p ∈ polar B) : (C).route ((C).launch p) = p.normal
  launch_route {q} (h : q ∈ f.spokes) (hp : (C).route q ∈ polar B) :
    (C).launch ((C).route q) = q.normal
  inward {T q} (h : q ∈ f.spokes) (hp : (C).route q ∈ polar T)
      {r} (hr : r ∈ uIcc 0 q.r) :
    (C).route (q.t, r, q.u) ∈ polar T

  k_cd {p} (h : p ∈ polar B) : ContDiffAt ℝ ∞ (C).k p
  hes_cd {p} (h : p ∈ polar B) : ContDiffAt ℝ ∞ (C).hes p
  factor_cd {p} (h : p ∈ polar B) : ContDiffAt ℝ ∞ (C).factor p
  phaseRem_cd {p} (h : p ∈ polar B) : ContDiffAt ℝ ∞ (C).phaseRem p
  boxRem_cd {p} (h : p ∈ polar B) : ContDiffAt ℝ ∞ (C).boxRem p
  k_normal {p} (h : p ∈ polar B) : (C).k p.normal = (C).k p
  hes_normal {p} (h : p ∈ polar B) : (C).hes p.normal = (C).hes p
  factor_normal {p} (h : p ∈ polar B) : (C).factor p.normal = (C).factor p
  phaseRem_normal {p} (h : p ∈ polar B) : (C).phaseRem p.normal = (C).phaseRem p
  boxRem_normal {p} (h : p ∈ polar B) : (C).boxRem p.normal = (C).boxRem p
  factor_pos {p} (h : p ∈ polar B) : 0 < (C).factor p
  factor_face {p} (h : p ∈ polar B) : p.r = 0 → (C).factor p = 1
  launch_time {p} (h : p ∈ polar B) : |p.t - ((C).launch p).t| ≤ 1.05 * |p.r|
  phase_expansion {p} (h : p ∈ polar B) :
    ((C).launch p).t = p.t - p.r + p.r ^ 2 * (C).phaseRem p
  box {p} (h : p ∈ polar B) :
    (C).factor p * WJ.boxJet (f.g (f.image i p))⁻¹ ((C).hes p) = -2 + p.r * (C).boxRem p
  shooting {p} (h : p ∈ polar B) :
    let z := f.aim i ((C).launch p)
    let τ := f.clock i p.t
    Through f.g f.field z.t z.phase τ ∧
    (z.atTime f.g τ).1 = f.image i p ∧
    (z.atTime f.g τ).cov f.g = (C).k p
  wav {p} (h : p ∈ polar B) : Wav (f.g (f.image i p)) ((C).k p)
  route_deriv {q} (h : q ∈ f.spokes) (hp : (C).route q ∈ polar B) :
    HasDerivAt (fun r => f.image i ((C).route (q.t, r, q.u)))
      ((C).factor ((C).route q) • f.ℓ i ((C).route q)) q.r

  φ_cd (s) {y} (h : y ∈ dia B) (hy : sp y ≠ 0) :
    ContDiffAt ℝ ∞ (f.φ i s) (f.chart i y)
  φ_pull {p} {s : Half} (h : p ∈ polar B) (hs : 0 < s.sign * p.r) :
    f.φ i s (f.image i p) = ((C).launch p).t
  grad_φ {p} {s : Half} (h : p ∈ polar B) (hs : 0 < s.sign * p.r) :
    grad (f.φ i s) (f.image i p) = (C).k p
  hess_φ {p} {s : Half} (h : p ∈ polar B) (hs : 0 < s.sign * p.r) :
    p.r • WJ.hess (f.φ i s) (f.image i p) = (C).hes p

  on_iff {p} {s : Half} {l} (h : p ∈ polar B) (hs : 0 < s.sign * p.r) (hl : l ∈ f.labels) :
    f.On i s l (f.image i p) ↔ (C).launch p = l.pnt p.r

/-- Everything local to the node neighborhoods, including times and
separation of diamonds. -/
structure LocalOK : Prop where
  L_pos : 0 < f.L
  small : B < 1 / 8
  P_pos : 0 < f.P
  width_pos : 0 < f.width
  short {l} : l ∈ f.labels → |l.1| < f.L / 100
  narrow {l} : l ∈ f.labels → rad l.2 < 1 / 8
  zero_label : 0 ∈ f.labels
  axis (i t) (h : |t| < B) : Node.Axis f.g (f.node i) t
  slice (i t) (h : |t| < B) : Node.Slice f.g (f.node i) (f.clock i t)
  good (i : Fin n) : Node.Good f.g (f.node i)
  star (i : Fin n) : f.FanOK i
  chart_cd (i : Fin n) {y} (h : y ∈ dia B) : ContDiffAt ℝ ∞ (f.chart i) y
  chart_ortho (i t) (h : |t| < B) :
    pull (f.g (f.center i t)) (jacmat (f.chart i) (tx t 0)) = eta 4
  toChart_cd (i : Fin n) {x} (h : x ∈ f.diamond i B) : ContDiffAt ℝ ∞ (f.toChart i) x
  left_inv (i : Fin n) {y} (h : y ∈ dia B) : f.toChart i (f.chart i y) = y
  clock_cd (i t) (h : |t| < B) : ContDiffAt ℝ ∞ (f.clock i) t
  clock_pos (i t) (h : |t| < B) : 0 < deriv (f.clock i) t
  clock_mono (i : Fin n) : StrictMonoOn (f.clock i) (Ioo (-B) B)
  diamond_open (i : Fin n) {T} (h : T ≤ B) : IsOpen (f.diamond i T)
  clocks_unique {i j t u k l} (ht : |t| < B) (hu : |u| < B)
      (eq : f.clock i t + f.step k 0 = f.clock j u + f.step l 0) : i = j ∧ k = l
  exterior_open : IsOpen f.exterior

  diamond_subset (i : Fin n) : f.diamond i B ⊆ f.field
  no_axis {i s l t} (ht : |t| < B) : ¬f.On i s l (f.center i t)
  seam_pass (i s) {l} (hl : l ∈ f.labels) :
    f.Pass i s l (f.seam i s)
  hole_iff {i s l x} (h : f.On i s l x) :
    x ∉ f.hole i ↔ 0 < s.sign * (x 0 - f.cut i s)
  seam_diamond (i s) {l} (hl : l ∈ f.labels) :
    f.place i l (f.seam i s) ∈ f.diamond i (8 * f.L)
  to_vertex {T i s l x} (hT : T ≤ B) (h : f.On i s l x) (hx : x ∈ f.diamond i T)
      {τ} (hτ : τ ∈ uIcc (f.clock i l.1) (x 0)) :
    f.place i l τ ∈ f.diamond i T

structure Framed : Prop where
  clocks_period (i t) (h : |t| < B) : f.clock i t ∈ Ioo 0 f.P

def volume (x : V 4) : ℝ := Real.sqrt |(f.g x).det|

/-- Scalar factor multiplying the emitted covariant stress
`Z(l) k ⊗ k` on a fundamental lane. Includes compensation for
the chamber's conformal normalization. -/
def flux (x : V 4) : ℝ :=
  Real.exp (2 * (x 0 - f.clock i (f.phase x))) /
    (f.volume x * f.nullVec x 0 * |(jacmat (f.map i) (f.inv x)).det|)

def current (x : V 4) : V 4 :=
  (Real.exp (-2 * x 0) * f.volume x * f.flux i x) • f.nullVec x

/-- Local and global lane geometry in the I chamber (`field`).
See also `Full`, `Core` with regularity. -/
structure Geometry : Prop extends f.LocalOK where
  field_open : IsOpen f.field
  reg {x} (hx : x ∈ f.field) : Regular f.g x
  per {x} (hx : x ∈ f.field) (m : ℤ) : f.g (x + f.step m) = f.g x
  upper : ∃ T, ∀ ⦃i s l τ⦄, f.Pass i s l τ → τ ≤ T
  past (i : Fin n) {l} (hl : l ∈ f.labels) {τ} (h : τ < f.clock i l.1) :
    f.Pass i .back l τ

  unique {i j m n' s t l e x} (h : f.Echo i m s l x) (h' : f.Echo j n' t e x) :
    i = j ∧ m = n' ∧ s = t ∧ l = e
  near {i m s l x} (h : f.Echo i m s l x) :
    ∀ᶠ y in 𝓝 x, f.Echo i m s (f.label y) y
  k_fly {i s l x} (h : f.On i s l x) : f.k x = (f.fly i l (x 0)).cov f.g
  wav {x} (h : x ∈ f.lanes) : Wav (f.g x) (f.k x)
  pass_open (i s) : IsOpen {z : Label × ℝ | f.Pass i s z.1 z.2}
  place_deriv {i s l τ} (h : f.Pass i s l τ) :
    HasDerivAt (f.place i l) (f.velocity (f.place i l τ)) τ
  on_limit {i s l x} (hx : x ∈ f.field) (hl : l ∈ f.labels)
      (h : (l, x) ∈ closure {z | f.On i s z.1 z.2}) :
    f.On i s l x ∨ x = f.center i l.1
  segment {i s l t u} (ht : f.Pass i s l t) (hu : f.Pass i s l u)
      {τ} (hτ : τ ∈ uIcc t u) : f.Pass i s l τ
  own {i j k s l x} (hx_on : f.Echo i k s l x) (hx : x ∈ f.diamond j B) :
    i = j ∧ k = 0

/-- Regularity of both lane coordinate maps. -/
structure Smooth (m : ℕ∞ω) (U : Set (V 4)) : Prop where
  order : 3 ≤ m
  g {x} (hx : x ∈ U) : ContDiffAt ℝ m f.g x
  map {i s l x} (h : f.On i s l x) (hx : x ∈ U) :
    ContDiffAt ℝ m (f.map i) (l.pack (x 0))
  label {x} (h : x ∈ f.lanes) (hx : x ∈ U) : ContDiffAt ℝ m f.label x

def LocFinite (x : V 4) : Prop :=
  ∃ K : Set ℤ, K.Finite ∧ ∀ᶠ y in 𝓝 x, ∀ ⦃i j s l⦄, f.Echo i j s l y → j ∈ K

/-- With finite regularity. Local finiteness of the lane system, off the red ray. -/
structure Full (m : ℕ) (red : Set (V 4)) : Prop extends f.Geometry where
  smooth : f.Smooth m f.field
  away {x} (hx : x ∈ f.lanes) : x ∉ red
  finite {x} (hx : x ∈ f.field \ red) : f.LocFinite x

/-- Regularized flux. At the face its value is the area-to-`da` conversion in
the direction needed for emission density (i.e., `da = d₂ * dΩ`). -/
def density (p : Label × ℝ) : ℝ :=
  if p.2 = 0 then skyDir p.1.2 2
  else p.2 ^ 2 * f.flux i (f.image i ((f.cone i).route (p.1.pnt p.2)))

/-- With full regularity on a wedge D (lies away from the red ray).
The regularity here is asked right up to edges, for lane points. -/
structure BaseCore (D : Set (V 4)) : Prop extends f.Geometry where
  openD : IsOpen D
  perD {x} (hx : x ∈ D) (m : ℤ) : x + f.step m ∈ D
  subset : closure D ⊆ f.field
  diamond (i : Fin n) : f.diamond i f.maxT ⊆ D
  smooth : f.Smooth ∞ (D ∪ (f.lanes ∩ closure D))
  finite {x} (hx : x ∈ D) : f.LocFinite x
  back {i l x} (h : f.On i .back l x) : x ∈ D
  pre {i l x} (h : f.On i .out l x) (hx : x ∈ D)
      {τ} (hτ : τ ∈ Icc (f.clock i l.1) (x 0)) : f.place i l τ ∈ D

/-- Includes flux properties: homogeneous transport equation
(in current conservation form) and the matching in polar coordinates.
See also `density_zero`, `LocalOK.density_eq`. -/
structure Core (D : Set (V 4)) : Prop extends f.BaseCore D where
  current_div {i s l x} (h : f.On i s l x) (hx : x ∈ D) :
    ∑ a, pd a (f.current i) x a = 0
  density_cd {i p l} (hp : p ∈ polar B)
      (hl : l ∈ f.labels) (h : (f.cone i).launch p = l.pnt p.r) :
    ContDiffAt ℝ ∞ (f.density i) (l, p.r)

end Fleet

/-! ### Label and point operations -/

variable {m : ℕ∞ω}

instance : Finite Half :=
  Finite.of_surjective (fun b : Bool => if b then Half.out else Half.back)
    (by rintro (_|_); exact ⟨true, rfl⟩; exact ⟨false, rfl⟩)

lemma Half.abs_sign (h : Half) : |h.sign| = 1 := by cases h <;> simp [Half.sign]
lemma Half.sign_ne (h : Half) : h.sign ≠ 0 := by cases h <;> simp [Half.sign]
lemma Half.sign_sign (h : Half) : h.sign * h.sign = 1 := by cases h <;> simp [Half.sign]
lemma Half.sign_sign_mul (h : Half) (x : ℝ) : h.sign * (h.sign * x) = x := by
  rw [← mul_assoc, h.sign_sign, one_mul]

lemma exists_half {r : ℝ} (hr : r ≠ 0) : ∃ h : Half, 0 < h.sign * r := by
  rcases hr.lt_or_gt with h|h
  · exact ⟨.back, by simpa [Half.sign] using h⟩
  · exact ⟨.out, by simpa [Half.sign] using h⟩

namespace Label

@[simp] lemma pack_time (l : Label) (t) : l.pack t 0 = t := rfl
@[simp] lemma unpack_pack (l : Label) (t) : unpack (l.pack t) = l := by simp [unpack, pack]
@[simp] lemma pack_unpack (x : V 4) : (unpack x).pack (x 0) = x := by
  rw [unpack, pack]
  simp only [tx_sp]

lemma cd_pack : ContDiff ℝ m (fun z : Label × ℝ => z.1.pack z.2) :=
  contDiff_snd.tx (contDiff_fst.fst.tx contDiff_fst.snd)

lemma cd_unpack : ContDiff ℝ m unpack :=
  ((contDiff_apply ℝ ℝ 0).comp contDiff_sp).prodMk (contDiff_sp.comp contDiff_sp)

lemma cd_pnt {z : Label × ℝ} (h : rad z.1.2 < 1) :
    ContDiffAt ℝ m (fun z : Label × ℝ => z.1.pnt z.2) z :=
  contDiffAt_id.fst.fst.prodMk
    (contDiffAt_id.snd.prodMk ((cd_skyDir h).comp z contDiffAt_id.fst.snd))

end Label

lemma open_dia (T) : IsOpen (dia T) :=
  isOpen_lt ((continuous_apply _).abs.add (continuous_const.mul
    (continuous_rad.comp continuous_sp))) continuous_const

lemma dia_time {T y} (h : y ∈ dia T) : |y 0| < T :=
  (le_add_of_nonneg_right (mul_nonneg (by norm_num) (rad_nonneg _))).trans_lt h

lemma dia_mono : Monotone dia := fun _ _ h _ hy => lt_of_lt_of_le hy h

namespace Pnt

@[simp] lemma point_time (p : Pnt) : p.point 0 = p.t := rfl

@[simp] lemma point_normal (p : Pnt) : p.normal.point = p.point := by
  simp only [normal, point, t, r, u, dir_dir]

@[simp] lemma normal_normal (p : Pnt) : p.normal.normal = p.normal := by
  simp only [normal, t, r, u, dir_dir]

lemma point_dia {T p} (hp : p ∈ Fleet.polar T) : p.point ∈ dia T := by
  simpa [point, dia, rad_smul, rad_dir hp.2] using hp.1

lemma normal_mem {T p} (hp : p ∈ Fleet.polar T) : p.normal ∈ Fleet.polar T :=
  ⟨hp.1, dir_eq_zero.not.mpr hp.2⟩

lemma cd_point {p : Pnt} (h : p.u ≠ 0) : ContDiffAt ℝ m point p :=
  contDiffAt_id.fst.tx
    (contDiffAt_id.snd.fst.smul ((contDiffAt_dir h).comp p contDiffAt_id.snd.snd))

lemma cd_normal {p : Pnt} (h : p.u ≠ 0) : ContDiffAt ℝ m normal p :=
  contDiffAt_id.fst.prodMk (contDiffAt_id.snd.fst.prodMk
    ((contDiffAt_dir h).comp p contDiffAt_id.snd.snd))

lemma sp_point_ne {p : Pnt} (h : p.u ≠ 0) (hr : p.r ≠ 0) : sp p.point ≠ 0 := by
  rw [point, sp_tx]
  exact smul_ne_zero hr (dir_eq_zero.not.mpr h)

end Pnt

@[simp] lemma point_signed (h : Half) (y : V 4) : (signed h y).point = y := by
  cases h <;> simp [signed, Half.sign, Pnt.point, Pnt.t, Pnt.r, Pnt.u, tx_sp]

lemma signed_mem (h : Half) {T y} (hT : y ∈ dia T) (hy : sp y ≠ 0) :
    signed h y ∈ Fleet.polar T := by
  refine ⟨?_, smul_ne_zero h.sign_ne (dir_eq_zero.not.mpr hy)⟩
  dsimp only [signed, Pnt.t, Pnt.r]
  rw [abs_mul, h.abs_sign, abs_of_nonneg (rad_nonneg _), one_mul]
  exact hT

lemma signed_pos (h : Half) {y} (hy : sp y ≠ 0) : 0 < h.sign * (signed h y).r := by
  simpa only [signed, Pnt.r, h.sign_sign_mul] using rad_pos_iff.mpr hy

lemma signed_point {p : Pnt} {h : Half} (hu : p.u ≠ 0) (hs : 0 < h.sign * p.r) :
    signed h p.point = p.normal := by
  rw [Pnt.point, signed, tx_zero, sp_tx, rad_smul, rad_dir hu, mul_one, Pnt.normal]
  have : h.sign * |p.r| = p.r := by
    conv => lhs; rhs; rw [← one_mul |p.r|, ← h.abs_sign, ← abs_mul]
    rw [abs_of_pos hs, h.sign_sign_mul]
  rw [this]
  have hs' : dir (p.r • dir p.u) = h.sign • dir p.u := by
    rw [dir, rad_smul, rad_dir hu, mul_one, smul_smul]
    have hr : |p.r| ≠ 0 := abs_ne_zero.mpr (right_ne_zero_of_mul hs.ne')
    rw [inv_mul_eq_iff_eq_mul₀ hr |>.mpr ((mul_comm ..).trans this).symm]
  rw [hs', smul_smul, h.sign_sign, one_smul]

lemma cd_signed (h : Half) {y} (hy : sp y ≠ 0) : ContDiffAt ℝ m (signed h) y :=
  (contDiff_apply ℝ ℝ 0).contDiffAt.prodMk ((contDiffAt_const.mul
    ((contDiffAt_rad hy).comp y contDiff_sp.contDiffAt)).prodMk
    ((contDiffAt_const (c := h.sign)).smul ((contDiffAt_dir hy).comp y contDiff_sp.contDiffAt)))

/-! ### Lanes -/

namespace Fleet

variable {n : ℕ} (f : Fleet n)

lemma cd_size : ContDiff ℝ m f.size :=
  ((contDiff_fst.pow 2).add (contDiff_sq_rad.comp contDiff_snd)).div_const _

lemma labels_open : IsOpen f.labels :=
  isOpen_lt (f.cd_size (m := ∞)).continuous continuous_const

lemma compact_labels (hw : 0 < f.width) (c : ℝ) : IsCompact {l | f.size l ≤ c} := by
  let r := √(c * f.width ^ 2)
  refine (isCompact_Icc (a := -r) (b := r) |>.prod (isCompact_rad_le r)).of_isClosed_subset
    (isClosed_le (f.cd_size (m := ∞)).continuous continuous_const) ?_
  intro l hl
  have h : l.1 ^ 2 + rad l.2 ^ 2 ≤ c * f.width ^ 2 := (div_le_iff₀ (pow_pos hw _)).mp hl
  constructor
  · apply abs_le.mp
    calc |l.1| = √(l.1 ^ 2) := (Real.sqrt_sq_eq_abs _).symm
         _ ≤ r := Real.sqrt_le_sqrt ((le_add_of_nonneg_right (sq_nonneg _)).trans h)
  · exact Real.le_sqrt_of_sq_le ((le_add_of_nonneg_left (sq_nonneg _)).trans h)

@[simp] lemma step_zero : f.step 0 = 0 := by simp [step, tx_zero_zero]

lemma step_add (k j : ℤ) : f.step (k + j) = f.step k + f.step j := by
  simp [step, add_mul, ← tx_add]

@[simp] lemma step_neg (k : ℤ) : f.step (-k) = - f.step k :=
  eq_neg_of_add_eq_zero_left (by rw [← step_add, neg_add_cancel, step_zero])

lemma step_sub (k j : ℤ) : f.step (k - j) = f.step k - f.step j := by
  simp only [sub_eq_add_neg, step_add, step_neg]

@[simp] lemma sp_step (k) : sp (f.step k) = 0 := sp_tx ..

lemma step_time (k) : f.step k 0 = k * f.P := rfl

@[simp] lemma add_mem_field {x : V 4} {k} : x + f.step k ∈ f.field ↔ x ∈ f.field := by
  simp [field, sp_add]

lemma add_mem_exterior {x : V 4} (hx : x ∈ f.exterior) (k) : x + f.step k ∈ f.exterior := by
  intro i j
  simpa only [step_sub, sub_sub_eq_add_sub] using hx i (j - k)

variable (i : Fin n)

@[simp] lemma place_time (l t) : f.place i l t 0 = t := rfl
@[simp] lemma map_time (x) : f.map i x 0 = x 0 := rfl

@[simp] lemma sky_t (l) : (f.sky i l).t = f.clock i l.1 := rfl

lemma place_vertex (l) : f.place i l (f.clock i l.1) = f.center i l.1 := by
  rw [← sky_t, place, fly, Sky.atTime, ray, Evolution.flow_self]
  exact tx_sp (f.center i l.1)

@[simp] lemma map_pack (l : Label) (t) : f.map i (l.pack t) = f.place i l t := by
  rw [map, Label.unpack_pack, Label.pack_time]

@[simp] lemma echo_zero (s l x) : f.Echo i 0 s l x ↔ f.On i s l x := by
  rw [Echo, step_zero, sub_zero]

variable {f i} {s : Half} {l : Label} {x : V 4} {τ : ℝ} {k : ℤ}

lemma Pass.on (h : f.Pass i s l τ) : f.On i s l (f.place i l τ) := ⟨h, rfl⟩

lemma On.field (h : f.On i s l x) : x ∈ f.field := by
  rw [← h.eq]
  exact h.through.mem _ right_mem_uIcc

lemma On.echo (h : f.On i s l x) : f.Echo i 0 s l x := (echo_zero ..).mpr h

lemma On.add (h : f.On i s l x) (k) : f.Echo i k s l (x + f.step k) := by
  rwa [Echo, add_sub_cancel_right]

lemma Echo.add (h : f.Echo i k s l x) (j) : f.Echo i (k + j) s l (x + f.step j) := by
  rw [Fleet.Echo, step_add, add_sub_add_right_eq_sub]
  exact h

lemma Echo.lanes (h : f.Echo i k s l x) : x ∈ f.lanes := ⟨_, _, _, _, h⟩
lemma On.lanes (h : f.On i s l x) : x ∈ f.lanes := h.echo.lanes

lemma add_mem_lanes (hx : x ∈ f.lanes) (k) : x + f.step k ∈ f.lanes := by
  obtain ⟨_, _, _, _, h⟩ := hx
  exact (h.add k).lanes

lemma lanes_subset_field (f : Fleet n) : f.lanes ⊆ f.field := by
  rintro x ⟨_, k, _, _, h⟩
  simpa only [sub_eq_add_neg, ← step_neg, add_mem_field] using On.field h

lemma label_spec (hx : x ∈ f.lanes) : ∃ i k s, f.Echo i k s (f.label x) x := by
  obtain ⟨_, _, _, _, h⟩ := hx
  exact Classical.epsilon_spec (show ∃ l i k s, f.Echo i k s l x from ⟨_, _, _, _, h⟩)

lemma label_small (hx : x ∈ f.lanes) : f.label x ∈ f.labels := by
  obtain ⟨_, _, _, h⟩ := label_spec hx
  exact On.toPass h |>.small

/-- In fact the epsilon-defined label is periodic everywhere, even without uniqueness. -/
lemma label_add (f : Fleet n) (x k) : f.label (x + f.step k) = f.label x := by
  unfold label
  congr 1
  funext l
  apply propext
  constructor
  · rintro ⟨_, _, _, h⟩
    have h' := h.add (-k)
    rw [step_neg, add_neg_cancel_right] at h'
    exact ⟨_, _, _, h'⟩
  · rintro ⟨_, _, _, h⟩
    exact ⟨_, _, _, h.add k⟩

lemma phase_add (f : Fleet n) (x k) : f.phase (x + f.step k) = f.phase x := by
  rw [phase, phase, label_add]

namespace Geometry

variable (G : f.Geometry)
include G

lemma echo_label (h : f.Echo i k s l x) : f.label x = l := by
  obtain ⟨_, _, _, h'⟩ := label_spec h.lanes
  exact (G.unique h' h).2.2.2

lemma on_label (h : f.On i s l x) : f.label x = l := G.echo_label h.echo

lemma near_on (h : f.On i s l x) : ∀ᶠ y in 𝓝 x, f.On i s (f.label y) y := by
  simpa only [echo_zero] using G.near h.echo

lemma lanes_open : IsOpen f.lanes := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨_, _, _, _, h⟩
  exact (G.near h).mono fun _ hy => hy.lanes

lemma inv_eq (h : f.On i s l x) : f.inv x = l.pack (x 0) := by
  rw [inv, G.on_label h]

lemma map_inv (h : f.On i s l x) : f.map i (f.inv x) = x := by
  rw [G.inv_eq h, map_pack, h.eq]

lemma germ_map_inv (h : f.On i s l x) : f.map i ∘ f.inv =ᶠ[𝓝 x] id :=
  (G.near_on h).mono fun _ hy => G.map_inv hy

lemma pack_open (i s) :
    IsOpen {y : V 4 | f.Pass i s (Label.unpack y) (y 0)} :=
  (G.pass_open i s).preimage
    ((Label.cd_unpack (m := ∞)).continuous.prodMk (continuous_apply _))

lemma inv_map {y} (h : f.Pass i s (Label.unpack y) (y 0)) :
    f.inv (f.map i y) = y :=
  (G.inv_eq h.on).trans (Label.pack_unpack y)

lemma germ_inv_map (h : f.On i s l x) : f.inv ∘ f.map i =ᶠ[𝓝 (f.inv x)] id := by
  have hm : f.Pass i s (Label.unpack (f.inv x)) (f.inv x 0) := by
    rw [G.inv_eq h, Label.unpack_pack, Label.pack_time]
    exact h.toPass
  exact mem_of_superset ((G.pack_open i s).mem_nhds hm) fun _ hy => G.inv_map hy

lemma nullVec_pos (hx : x ∈ f.lanes) : 0 < f.nullVec x 0 :=
  neg_pos.mpr (G.wav hx).neg

end Geometry

/-! ### Diamonds and overlap -/

lemma chart_time (f : Fleet n) (i y) : f.chart i y 0 = f.clock i (y 0) :=
  Node.time_place ..

lemma chart_center (f : Fleet n) (i t) : f.chart i (tx t 0) = f.center i t :=
  Node.place_center ..

lemma center_zero (f : Fleet n) (i) : f.center i 0 = (f.node i).event := Node.center_zero ..

lemma diamond_mono (f : Fleet n) (i) : Monotone (f.diamond i) :=
  fun _ _ h => image_mono (dia_mono h)

lemma image_mem (f : Fleet n) (i) {p T} (hp : p ∈ polar T) :
    f.image i p ∈ f.diamond i T := ⟨_, Pnt.point_dia hp, rfl⟩

lemma polar_open (T) : IsOpen (polar T) :=
  (isOpen_lt (continuous_fst.abs.add (continuous_const.mul continuous_snd.fst.abs))
    continuous_const).inter (isClosed_eq continuous_snd.snd continuous_const).isOpen_compl

lemma spokes_open (f : Fleet n) : IsOpen f.spokes :=
  (isOpen_lt continuous_fst.abs continuous_const).inter
    ((isOpen_lt continuous_snd.fst.abs continuous_const).inter
      (isClosed_eq continuous_snd.snd continuous_const).isOpen_compl)

namespace LocalOK

variable (h : f.LocalOK)
include h

lemma maxT_pos : 0 < f.maxT := mul_pos (by norm_num) h.L_pos

lemma cd_image (i) {p} (hp : p ∈ polar f.maxT) :
    ContDiffAt ℝ ∞ (f.image i) p :=
  (h.chart_cd i (Pnt.point_dia hp)).comp p (Pnt.cd_point hp.2)

lemma toChart_mem {T} (hT : T ≤ f.maxT) (hx : x ∈ f.diamond i T) :
    f.toChart i x ∈ dia T := by
  obtain ⟨_, hy, rfl⟩ := hx
  rwa [h.left_inv i (dia_mono hT hy)]

lemma right_inv (hx : x ∈ f.diamond i f.maxT) :
    f.chart i (f.toChart i x) = x := by
  obtain ⟨_, hy, rfl⟩ := hx
  rw [h.left_inv i hy]

lemma off_axis (hx : f.On i s l x) (hd : x ∈ f.diamond i f.maxT) :
    sp (f.toChart i x) ≠ 0 := by
  obtain ⟨y, hy, rfl⟩ := hd
  rw [h.left_inv i hy]
  intro he
  apply h.no_axis (s := s) (l := l) (dia_time hy)
  rw [← chart_center, ← he, tx_sp]
  exact hx

lemma label_time (hl : l ∈ f.labels) : |l.1| < f.maxT :=
  (h.short hl).trans (by unfold maxT; linarith only [h.L_pos])

lemma eight : 8 * f.L ≤ f.maxT :=
  mul_le_mul_of_nonneg_right (by norm_num) h.L_pos.le

lemma hole_diamond (i) : f.hole i ⊆ f.diamond i (8 * f.L) := by
  apply image_mono
  rintro y ⟨h₁, h₂⟩
  change |y 0| + 2 * rad (sp y) < _
  linarith only [h₁, h₂, h.L_pos]

lemma center_hole (i) {t} (ht : |t| ≤ f.L) : f.center i t ∈ f.hole i := by
  refine ⟨_, ⟨ht, ?_⟩, chart_center ..⟩
  rw [sp_tx, rad_zero]
  exact (mul_pos (by norm_num) h.L_pos).le

lemma diamond_unique {j : Fin n} {u : ℤ}
    (hx : x - f.step k ∈ f.diamond i f.maxT)
    (hx' : x - f.step u ∈ f.diamond j f.maxT) : i = j ∧ k = u := by
  obtain ⟨_, hy, e⟩ := hx
  obtain ⟨_, hz, e'⟩ := hx'
  apply h.clocks_unique (dia_time hy) (dia_time hz)
  rw [← chart_time, ← chart_time, e, e', Pi.sub_apply, Pi.sub_apply,
    sub_add_cancel, sub_add_cancel]

lemma seam_past_cut (i) (s : Half) : 0 < s.sign * (f.seam i s - f.cut i s) := by
  cases s
  · simp only [seam, cut, Half.sign, one_mul, sub_pos]
    exact h.clock_mono i
      ⟨(neg_neg_of_pos h.maxT_pos).trans h.L_pos, by unfold maxT; linarith only [h.L_pos]⟩
      ⟨(neg_neg_of_pos h.maxT_pos).trans (mul_pos (by norm_num) h.L_pos),
        by unfold maxT; linarith only [h.L_pos]⟩ (by linarith only [h.L_pos])
  · simp only [seam, cut, Half.sign, neg_one_mul, neg_pos, sub_neg]
    exact h.clock_mono i
      ⟨by unfold maxT; linarith only [h.L_pos], by unfold maxT; linarith only [h.L_pos]⟩
      ⟨by unfold maxT; linarith only [h.L_pos], (neg_neg_of_pos h.L_pos).trans h.maxT_pos⟩
      (by linarith only [h.L_pos])

lemma signed_on {y} (hy : y ∈ dia f.maxT) (hx : f.On i s l (f.chart i y)) :
    sp y ≠ 0 ∧
    (f.cone i).launch (signed s y) = l.pnt (signed s y).r := by
  have ho := h.off_axis hx ⟨_, hy, rfl⟩
  rw [h.left_inv i hy] at ho
  refine ⟨ho, ((h.star i).on_iff (signed_mem s hy ho) (signed_pos s ho) hx.small).mp ?_⟩
  rw [image, point_signed]
  exact hx

lemma ray_time_bd {y} (hy : y ∈ dia f.maxT) (hx : f.On i s l (f.chart i y)) :
    |y 0| < 1.05 * rad (sp y) + f.L / 100 := by
  obtain ⟨ho, he⟩ := h.signed_on hy hx
  have ht := (h.star i).launch_time (signed_mem s hy ho)
  rw [he] at ht
  change |y 0 - l.1| ≤ 1.05 * |s.sign * rad (sp y)| at ht
  rw [abs_mul, s.abs_sign, abs_of_nonneg (rad_nonneg _), one_mul] at ht
  have ha := abs_add_le (y 0 - l.1) l.1
  rw [sub_add_cancel] at ha
  exact ha.trans_lt (add_lt_add_of_le_of_lt ht (h.short hx.small))

lemma overlap_rad {y} (hy : y ∈ dia f.maxT) (hx : f.On i s l (f.chart i y))
    (he : f.chart i y ∈ f.exterior) :
    f.L / 2 < rad (sp y) := by
  by_contra! hn
  have ht := h.ray_time_bd hy hx
  apply he i 0
  rw [step_zero, sub_zero]
  exact ⟨_, ⟨by linarith only [hn, ht, h.L_pos], by linarith only [hn, h.L_pos]⟩, rfl⟩

lemma seam_rad {y} (hy : y ∈ dia f.maxT) (hx : f.On i s l (f.chart i y))
    (ht : f.chart i y 0 = f.seam i s) :
    f.L < rad (sp y) := by
  have ho : |s.sign * (2 * f.L)| = 2 * f.L := by
    rw [abs_mul, s.abs_sign, abs_of_pos (mul_pos (by norm_num) h.L_pos), one_mul]
  rw [chart_time, seam] at ht
  have eq := (h.clock_mono i).injOn (abs_lt.mp (dia_time hy))
    (abs_lt.mp (ho.trans_lt (by unfold maxT; linarith only [h.L_pos]))) ht
  have hb := h.ray_time_bd hy hx
  rw [eq, ho] at hb
  linarith only [hb, h.L_pos]

end LocalOK

lemma Framed.diamond_time (h : f.Framed) (hx : x ∈ f.diamond i f.maxT) : x 0 ∈ Ioo 0 f.P := by
  obtain ⟨_, hy, rfl⟩ := hx
  rw [chart_time]
  exact h.clocks_period _ _ (dia_time hy)

namespace Geometry

variable (G : f.Geometry)
include G

lemma exterior_iff (h : f.On i s l x) :
    x ∈ f.exterior ↔ 0 < s.sign * (x 0 - f.cut i s) := by
  rw [← G.hole_iff h]
  refine ⟨fun hx => by simpa using hx i 0, ?_⟩
  intro hn j k hx
  have hx' := f.diamond_mono _ G.eight (G.hole_diamond _ hx)
  have he : f.Echo i (-k) s l (x - f.step k) := by
    simpa [sub_eq_add_neg] using h.add (-k)
  obtain ⟨rfl, hz⟩ := G.own he hx'
  simp [neg_eq_zero.mp hz] at hx
  exact hn hx

lemma seam_place (i s) (hl : l ∈ f.labels) :
    f.place i l (f.seam i s) ∈ f.exterior ∩ f.diamond i (8 * f.L) :=
  ⟨(G.exterior_iff (G.seam_pass i s hl).on).mpr (G.seam_past_cut i s), G.seam_diamond _ _ hl⟩

lemma on_diamond (hl : x ∈ f.lanes) (hx : x ∈ f.diamond i f.maxT) :
    ∃ s, f.On i s (f.label x) x := by
  obtain ⟨_, _, _, he⟩ := label_spec hl
  obtain ⟨rfl, rfl⟩ := G.own he hx
  exact ⟨_, (echo_zero ..).mp he⟩

lemma phase_eq (h : f.On i s l x) (hd : x ∈ f.diamond i f.maxT) :
    f.phase x = f.φ i s x := by
  rw [phase, G.on_label h, φ]
  have ho := G.off_axis h hd
  have hp := signed_mem s (G.toChart_mem le_rfl hd) ho
  have eq := (G.star i).on_iff hp (signed_pos s ho) h.small
  rw [image, point_signed, G.right_inv hd] at eq
  rw [eq.mp h]
  rfl

end Geometry

/-! ### Segments -/

namespace Geometry

variable (G : f.Geometry) {y : V 4} (hx : f.On i s l x) (hy : f.On i s l y)
include G hx hy

lemma through_exterior (hτ : τ ∈ uIcc (x 0) (y 0))
    (hx' : x ∈ f.exterior) (hy' : y ∈ f.exterior) : f.place i l τ ∈ f.exterior := by
  rw [G.exterior_iff (G.segment hx.toPass hy.toPass hτ).on, place_time]
  rw [G.exterior_iff hx] at hx'
  rw [G.exterior_iff hy] at hy'
  cases s
  · simp only [Half.sign, one_mul, sub_pos] at *
    exact (lt_min hx' hy').trans_le hτ.1
  · simp only [Half.sign, neg_one_mul, neg_pos, sub_neg] at *
    exact hτ.2.trans_lt (max_lt hx' hy')

lemma through_diamond (hτ : τ ∈ uIcc (x 0) (y 0)) {T} (hT : T ≤ f.maxT)
    (hx' : x ∈ f.diamond i T) (hy' : y ∈ f.diamond i T) :
    f.place i l τ ∈ f.diamond i T := by
  rcases uIcc_subset_uIcc_union_uIcc (b := f.clock i l.1) hτ with h | h
  · exact G.to_vertex hT hx hx' (by rw [uIcc_comm]; exact h)
  · exact G.to_vertex hT hy hy' h

end Geometry

namespace BaseCore

variable {D : Set (V 4)} (G : f.BaseCore D)
include G

lemma vertex (i) (hl : l ∈ f.labels) : f.center i l.1 ∈ D := by
  apply G.diamond
  exact ⟨tx l.1 0, by simpa [dia] using G.label_time hl, chart_center ..⟩

lemma initial (h : f.On i s l x) (hx : x ∈ D) (hτ : τ ∈ uIcc (f.clock i l.1) (x 0)) :
    f.place i l τ ∈ D := by
  have hs := h.side
  cases s
  · simp only [sky_t, Half.sign, one_mul, sub_pos] at hs
    rw [uIcc_of_le hs.le] at hτ
    exact G.pre h hx hτ
  · simp only [sky_t, Half.sign, neg_one_mul, neg_pos, sub_neg] at hs
    rw [uIcc_of_ge hs.le] at hτ
    rcases hτ.2.eq_or_lt with rfl | lt
    · rw [place_vertex]
      exact G.vertex i h.small
    · exact G.back (G.past i h.small lt).on

lemma through {y} (hx : f.On i s l x) (hy : f.On i s l y) (hτ : τ ∈ uIcc (x 0) (y 0))
    (hx' : x ∈ D) (hy' : y ∈ D) :
    f.place i l τ ∈ D := by
  rcases uIcc_subset_uIcc_union_uIcc (b := f.clock i l.1) hτ with h | h
  · exact G.initial hx hx' (by rw [uIcc_comm]; exact h)
  · exact G.initial hy hy' h

end BaseCore

/-! ### Smoothness -/

variable {U : Set (V 4)}

namespace Smooth

variable (h : f.Smooth m U)
include h

lemma phase (hl : x ∈ f.lanes) (hx : x ∈ U) : ContDiffAt ℝ m f.phase x :=
  (h.label hl hx).fst

lemma inv (hl : x ∈ f.lanes) (hx : x ∈ U) : ContDiffAt ℝ m f.inv x :=
  Label.cd_pack.contDiffAt.comp _ ((h.label hl hx).prodMk (contDiff_apply ℝ ℝ 0).contDiffAt)

lemma place (hp : f.Pass i s l τ) (hx : f.place i l τ ∈ U) :
    ContDiffAt ℝ m (fun z : Label × ℝ => f.place i z.1 z.2) (l, τ) := by
  simp_rw [← map_pack]
  exact (h.map hp.on hx).comp (f := fun z : Label × ℝ => z.1.pack z.2) (l, τ)
    Label.cd_pack.contDiffAt

lemma mono {U'} (s : U' ⊆ U) : f.Smooth m U' where
  order := h.order
  map e hx := h.map e (s hx)
  label e hx := h.label e (s hx)
  g hx := h.g (s hx)

end Smooth

lemma BaseCore.smoothD {D} (G : f.BaseCore D) : f.Smooth ∞ D :=
  G.smooth.mono subset_union_left

@[simp] lemma density_zero (f : Fleet n) (i) (l) : f.density i (l, 0) = skyDir l.2 2 := by
  simp [density]

lemma LocalOK.density_eq (G : f.LocalOK) {p} (hp : p ∈ polar f.maxT) (hr : p.r ≠ 0)
    (h : (f.cone i).launch p = l.pnt p.r) :
    p.r ^ 2 * f.flux i (f.image i p) = f.density i (l, p.r) := by
  simp only [density, ite_eq_right hr, ← h, (G.star i).route_launch hp, image, Pnt.point_normal]

/-! ### Off-lane neighborhoods -/

namespace Geometry

variable (G : f.Geometry)
include G

lemma off_tag (hx : x ∈ f.field) {c} (hc : c < 16)
    (hn : ∀ l, f.size l ≤ c → ¬f.On i s l x)
    (hv : ∀ l, f.size l ≤ c → x ≠ f.center i l.1) :
    ∀ᶠ y in 𝓝 x, ∀ l, f.On i s l y → c < f.size l := by
  have h : {l | f.size l ≤ c} ×ˢ {x} ⊆ (closure {z | f.On i s z.1 z.2})ᶜ := by
    rintro ⟨l, y⟩ ⟨(hl : f.size l ≤ c), (rfl : y = x)⟩ hm
    exact (G.on_limit hx (hl.trans_lt hc) hm).elim (hn l hl) (hv l hl)
  obtain ⟨_, _, _, ho, h₁, h₂, hp⟩ :=
    generalized_tube_lemma (f.compact_labels G.width_pos c) isCompact_singleton
      isClosed_closure.isOpen_compl h
  filter_upwards [ho.mem_nhds (h₂ rfl)] with y hy l hl
  exact lt_of_not_ge fun hle => @hp (l, y) ⟨h₁ hle, hy⟩ (subset_closure hl)

/-- Off a closed label ball and corresponding vertices, one stays off. -/
lemma off (hx : x ∈ f.field) (hf : f.LocFinite x) {c} (hc : c < 16)
    (hn : x ∈ f.lanes → c < f.size (f.label x))
    (hv : ∀ i k l, f.size l ≤ c → x - f.step k ≠ f.center i l.1) :
    ∀ᶠ y in 𝓝 x, y ∈ f.lanes → c < f.size (f.label y) := by
  obtain ⟨K, hK, hk⟩ := hf
  have : ∀ᶠ y in 𝓝 x, ∀ k ∈ K, ∀ i s l, f.Echo i k s l y → c < f.size l := by
    refine hK.eventually_all.mpr fun k _ => eventually_all.mpr fun i =>
      eventually_all.mpr fun s => ?_
    have hm : x - f.step k ∈ f.field := by rwa [sub_eq_add_neg, ← step_neg, add_mem_field]
    refine (tendsto_id.sub tendsto_const_nhds).eventually
      (G.off_tag (s := s) hm hc ?_ (hv i k))
    intro l hl h
    have he : f.Echo i k s l x := h
    rw [← G.echo_label he] at hl
    exact (hn he.lanes).not_ge hl
  filter_upwards [hk, this] with y hy hm hl
  obtain ⟨_, _, _, he⟩ := label_spec hl
  exact hm _ (hy he) _ _ _ he

lemma off_ext (hx : x ∈ f.field) (hf : f.LocFinite x) (he : x ∈ f.exterior)
    (hn : x ∉ f.lanes) {c} (hc : c < 16) :
    ∀ᶠ y in 𝓝 x, y ∈ f.lanes → c < f.size (f.label y) := by
  refine G.off hx hf hc (fun hl => (hn hl).elim) ?_
  intro i k l hl eq
  apply he i k
  rw [eq]
  exact G.center_hole _ ((G.short (hl.trans_lt hc)).le.trans (by linarith only [G.L_pos]))

end Geometry

end Fleet

/-! ### Local construction -/

/-- Construction contract for the local part, independent of
global geometry and clearing. -/
class LocalTheory : Prop where
  exists_local {n : ℕ} {g : Met} {P R : ℝ} {node : Fin n → Node}
      (hp : 0 < P) (h : ∀ i, (node i).Good g)
      (hr : ∀ i, rad (sp (node i).event) < R)
      (hd : ∀ i j (k : ℤ), (node i).time = (node j).time + k * P → i = j) :
    ∀ᶠ L in 𝓝[>] (0 : ℝ), ∀ᶠ width in 𝓝[>] (0 : ℝ),
      ∃ cone, (Fleet.mk g P R node L width cone).LocalOK
  core {n : ℕ} {f : Fleet n} {D : Set (V 4)} : f.BaseCore D → f.Core D

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray
