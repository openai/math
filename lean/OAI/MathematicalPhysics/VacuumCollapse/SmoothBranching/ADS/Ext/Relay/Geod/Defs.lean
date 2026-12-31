module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseSolveAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Chart
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Geodesic toolkit: vocabulary

We work in K Cartesian spacetime coordinates of the exterior solver. This
toolkit supplies stable geodesic flow, ray generation from restricted
wave covectors on launch sections, the neighboring strip eikonal patches,
and exact tricks with Jacobi fields, including those needed for the chirp.
Compare ADS rgeo ("Phase launches in strips" etc.).

* `Guide`: shoot one congruence. Its position map is `Guide.Z`.
* `Fringe`: launch parameters for shooting strip patches about that
  congruence. Inputs to the WKB lens include `Fringe.tile`, `u`, `hit`.
* `Tank`: a tube estimate for geodesic stability. It and `Safe` result
  from just two ordinary derivatives and analytic widths. `Ready` gives
  useful sufficient conditions for `Guide` and `Fringe`.
* `Raw` operations: corresponding real symbols. No geometric claims
  *in* ℝ; the rendering results are about reading outputs in K.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Set ZoomCalc DSL
open ZoomCalc.Cart (size)
open scoped Matrix

set_option genSizeOf false
set_option genInjectivity false

abbrev Vec4 (A : Type) := Fin 4 → A
abbrev Mat4 (A : Type) := Matrix (Fin 4) (Fin 4) A
abbrev Background (A : Type) := Vec4 A → Mat4 A

/-- Position and momentum (covector), with momentum **minus** metric dual
of the velocity. -/
abbrev Phase (A : Type) := Vec4 A × Vec4 A

section Algebra
variable {A : Type}

/-- Pack three launch components and one last component. -/
def pack (k : Launch A) (t : A) : Vec4 A :=
  Fin.snoc k t

/-- Four columns, last column singled out. -/
def basis4 (J : Fin 3 → Vec4 A) (L : Vec4 A) : Mat4 A :=
  Matrix.of fun i => pack (fun j => J j i) (L i)

/-- Root data at a launch. -/
structure Socket (A : Type) where
  /-- Metric there -/
  g : Mat4 A
  /-- Columns: three launch derivatives, transverse lead -/
  E : Mat4 A
  /-- Restricted covector -/
  k : Launch A

variable [Field A]

/-- Contraction, without symmetry assumptions. -/
def bil {n : Type} [Fintype n] (g : Matrix n n A) (v w : n → A) : A :=
  v ⬝ᵥ (g *ᵥ w)

namespace Socket
variable (d : Socket A)

/-- Section conormal normalized by the transverse lead. -/
def n : Vec4 A := (d.E⁻¹)ᵀ *ᵥ pack 0 1

/-- Extension of the covector zero on the lead. -/
def P : Vec4 A := (d.E⁻¹)ᵀ *ᵥ pack d.k 0

/- Null extension P + λ n. Quadratic aλ² - 2bλ + c = 0; take the
branch with velocity positively transverse. -/

def a : A := bil d.g⁻¹ d.n d.n

def b : A := -bil d.g⁻¹ d.n d.P

def c : A := bil d.g⁻¹ d.P d.P

def delta : A := d.b ^ 2 - d.a * d.c

def rootWith (sqrt : A → A) : Vec4 A :=
  d.P + (d.c / (d.b + sqrt d.delta)) • d.n

end Socket

/-- Velocity at a phase point. -/
def vel (g : Background A) (z : Phase A) : Vec4 A :=
  -((g z.1)⁻¹ *ᵥ z.2)

end Algebra

section
variable [Zoom]

@[no_expose]
def Socket.root (d : Socket K) : K4 := d.rootWith K.sqrt

theorem Socket.root_def (d : Socket K) : d.root = d.rootWith K.sqrt := by exact Eq.refl _

/-- Geodesic field (Hamiltonian `-1/2 * bil g⁻¹ p p`). -/
def ham (g : Background K) (z : Phase K) : Phase K :=
  let v := vel g z
  (v, fun i => -bil (difZ g z.1 (Pi.single i 1)) v v / 2)

/-- Symbol for geodesic flow from time 0. -/
@[no_expose]
def sail (g : Background K) (z : Phase K) (s : K) : Phase K :=
  flowZ (fun _ => ham g) 0 z s

theorem sail_def (g : Background K) :
    sail g = flowZ (fun _ => ham g) 0 := by exact Eq.refl _

end

/-! ## Rays and strips -/

/-- Data generating a congruence from a section. -/
structure Guide (A : Type) where
  g : Background A
  /-- Launch position -/
  q : Launch A → Vec4 A
  /-- A vector positively transverse to launch -/
  lead : Launch A → Vec4 A
  /-- Restricted covector at launch -/
  j : Launch A → Launch A

/-- Strip patch data. For an active strip we will have
`j = d(base) + tilt * d(tile)`. -/
structure Fringe (A : Type) where
  /-- Strip function T (before division by wavelength) -/
  tile : Launch A → A
  /-- Central value U -/
  base : Launch A → A
  /-- First-order coefficient χ -/
  tilt : Launch A → A
  /-- Free second derivative H in strip coordinate -/
  focus : Launch A → A
  /-- Relabeling knob B -/
  bias : Launch A → Launch A

namespace Fringe
variable {A : Type} [Field A] (f : Fringe A)

/-- Label change. `μ` stands for tile minus strip level. -/
def m (μ : A) (ℓ : Launch A) : Launch A :=
  ℓ + μ • f.bias ℓ

/-- Adjusted `μ`. -/
def nu (μ : A) (ℓ : Launch A) : A :=
  μ + (f.tile (f.m μ ℓ) - f.tile ℓ)

/-- Launch scalar generating the patch. -/
def u (μ : A) (ℓ : Launch A) : A :=
  let l := f.m μ ℓ
  let ν := f.nu μ ℓ
  f.base l + ν * f.tilt l + ν^2 / 2 * f.focus l

/-- Restricted covector at adjusted launch; `l` here already includes the shift. -/
def keyWith (grad : (Launch A → A) → Launch A → Launch A)
    (d : Guide A) (ν : A) (l : Launch A) : Launch A :=
  d.j l + ν • (grad f.tilt l + f.focus l • grad f.tile l) +
    (ν^2 / 2) • grad f.focus l

end Fringe

namespace Guide
variable [Zoom] (d : Guide K)

def frame (ℓ : Launch K) : Mat4 K :=
  basis4 (fun i => difZ d.q ℓ (Pi.single i 1)) (d.lead ℓ)

def socket (ℓ k : Launch K) : Socket K :=
  ⟨d.g (d.q ℓ), d.frame ℓ, k⟩

def start (ℓ k : Launch K) : Phase K :=
  (d.q ℓ, (d.socket ℓ k).root)

/-- Shoot with a given restricted covector. -/
def run (ℓ k : Launch K) (s : K) : Phase K :=
  sail d.g (d.start ℓ k) s

/-- Central family. -/
def ride (a : Coord K) : Phase K :=
  d.run a.1 (d.j a.1) a.2

/-- Central family, position. -/
def Z (a : Coord K) : K4 :=
  (d.ride a).1

end Guide

section
variable [Zoom]

def grad3 (f : Launch K → K) (ℓ : Launch K) : Launch K :=
  fun i => difZ f ℓ (Pi.single i 1)

namespace Fringe
variable (f : Fringe K) (d : Guide K)

def key (μ : K) (ℓ : Launch K) : Launch K :=
  f.keyWith grad3 d (f.nu μ ℓ) (f.m μ ℓ)

/-- Patch trajectory, the leaf having strip level tile minus μ. -/
def trip (μ : K) (a : Coord K) : Phase K :=
  d.run (f.m μ a.1) (f.key d μ a.1) a.2

/-- Patch trajectory, position. -/
def hit (μ : K) (a : Coord K) : K4 :=
  (f.trip d μ a).1

@[simp] theorem key_zero (ℓ : Launch K) : f.key d 0 ℓ = d.j ℓ := by
  simp [key, keyWith, nu, m]

@[simp] theorem trip_zero (a : Coord K) : f.trip d 0 a = d.ride a := by
  simp [trip, m, Guide.ride]

@[simp] theorem hit_zero (a : Coord K) : f.hit d 0 a = d.Z a := by
  simp [hit, Guide.Z]

end Fringe
end

/-! ## Real rendering recipes -/

namespace Raw
variable (τ : ℝ)

/-- Like `Geod.ham`, with rendering scale τ to take derivatives. -/
def ham (g : Background ℝ) (z : Phase ℝ) : Phase ℝ :=
  let v := vel g z
  (v, fun i => -bil (Render.difZ τ g z.1 (Pi.single i 1)) v v / 2)

@[no_expose]
def sail (g : Background ℝ) (z : Phase ℝ) (s : ℝ) : Phase ℝ :=
  Render.flow (fun _ => ham τ g) 0 z s

theorem sail_def (g : Background ℝ) :
    sail τ g = Render.flow (fun _ => ham τ g) 0 := by exact Eq.refl _

@[no_expose]
def root (w : Socket ℝ) : Vec4 ℝ := w.rootWith Real.sqrt

theorem root_def (w : Socket ℝ) : root w = w.rootWith Real.sqrt := by exact Eq.refl _

section
variable (d : Guide ℝ)

def frame (ℓ : Launch ℝ) : Mat4 ℝ :=
  basis4 (fun i => Render.difZ τ d.q ℓ (Pi.single i 1)) (d.lead ℓ)

def socket (ℓ k : Launch ℝ) : Socket ℝ :=
  ⟨d.g (d.q ℓ), frame τ d ℓ, k⟩

def start (ℓ k : Launch ℝ) : Phase ℝ :=
  (d.q ℓ, root (socket τ d ℓ k))

def run (ℓ k : Launch ℝ) (s : ℝ) : Phase ℝ :=
  sail τ d.g (start τ d ℓ k) s

def ride (a : Coord ℝ) : Phase ℝ :=
  run τ d a.1 (d.j a.1) a.2

def Z (a : Coord ℝ) : Vec4 ℝ :=
  (ride τ d a).1

end

def grad3 (u : Launch ℝ → ℝ) (ℓ : Launch ℝ) : Launch ℝ :=
  fun i => Render.difZ τ u ℓ (Pi.single i 1)

variable (f : Fringe ℝ) (d : Guide ℝ)

def key (μ : ℝ) (ℓ : Launch ℝ) : Launch ℝ :=
  f.keyWith (grad3 τ) d (f.nu μ ℓ) (f.m μ ℓ)

def trip (μ : ℝ) (a : Coord ℝ) : Phase ℝ :=
  run τ d (f.m μ a.1) (key τ f d μ a.1) a.2

def hit (μ : ℝ) (a : Coord ℝ) : Vec4 ℝ :=
  (trip τ f d μ a).1

end Raw

/-! ## Stable geodesic flow vocabulary -/

variable [Zoom]

/-- Units for flow estimates: position and momentum.
The corresponding time unit is `x / p`. -/
structure Scale where
  x : K
  p : K

namespace Scale
variable (w : Scale)

/-- Elapsed time in units. -/
def time (s : K) : K :=
  w.p / w.x * s

/-- Express a phase vector in units. -/
def un (z : Phase K) : Phase K :=
  (w.x⁻¹ • z.1, w.p⁻¹ • z.2)

/-- Inverse of `un` (for positive scales). -/
def re (z : Phase K) : Phase K :=
  (w.x • z.1, w.p • z.2)

/-- Adequate pricing of scales for microanalytic transport. -/
structure Pays (h : ℝ) : Prop where
  price_x : Price (-h) w.x
  price_p : Price (-h) w.p
  low_x : Low h w.x
  low_p : Low h w.p

end Scale

/-- Metric's derivative array, times the position unit. -/
def gradG (w : Scale) (g : Background K) (x : K4) : Fin 4 → Mat4 K :=
  fun i => w.x • difZ g x (Pi.single i 1)

/-- Metric's Hessian array, times the position unit squared. -/
def hessG (w : Scale) (g : Background K) (x : K4) : Fin 4 → Fin 4 → Mat4 K :=
  fun i => w.x • difZ (gradG w g) x (Pi.single i 1)

/-- Metric control at a point. Symmetry not needed for pure flow estimates. -/
structure Bounds (w : Scale) (B L : K) (g : Background K) (x : K4) : Prop where
  det_ne : (g x).det ≠ 0
  val : size (g x) ≤ B
  inv : size ((g x)⁻¹) ≤ B
  grad : size (gradG w g x) ≤ B
  hess : size (hessG w g x) ≤ L

/-- Spatial points of the tube. -/
def tube (w : Scale) (r : K) (c : K → Phase K) : Set K4 :=
  {x | ∃ t ∈ Icc (0 : K) 1, size (x - (c t).1) ≤ r * w.x}

/-- Liftability and uniform analytic width through a set of positions, with halo. -/
def Breathes (g : Background K) (U : Set K4) : Prop :=
  ∃ e : ℝ, LiftsOn g {y | ∃ x ∈ U, y ∈ disc e x} ∧
           ∀ x ∈ U, Hol g (disc e x)

/-- Tube of metric control, centered on the path `c`. No ODE assumed.
Time `t` here runs from 0 to 1; `s` the target elapsed time.
`L t` handles concentrated curvature. -/
structure Tank (w : Scale) (B r : K) (L : K → K) (g : Background K)
    (c : K → Phase K) (s : K) : Prop where
  pos_x : 0 < w.x
  pos_p : 0 < w.p
  one_le : 1 ≤ B
  pos_r : 0 < r
  le_one : r ≤ 1
  major {t} : t ∈ Icc 0 1 → 1 ≤ L t
  lifts_major : LiftsOn L (Icc 0 1)
  budget : (∫ᶻ t in (0 : K)..1, L t) ≤ B
  lifts : LiftsOn c (Icc 0 1)
  time : |w.time s| ≤ B
  momentum {t} : t ∈ Icc (0 : K) 1 → size (c t).2 ≤ B * w.p
  breathes : Breathes g (tube w r c)
  bounds {t x} : t ∈ Icc (0 : K) 1 → size (x - (c t).1) ≤ r * w.x →
    Bounds w B (L t) g x

/-- Optional enhancement for prefix paths. -/
def PrefixBudget (B : K) (L : K → K) : Prop :=
  ∀ t ∈ Icc (0 : K) 1, (∫ᶻ u in (0 : K)..1, L (t*u)) ≤ B

/-- Normalized flow path. -/
def track (g : Background K) (z : Phase K) (s : K) (t : K) : Phase K :=
  sail g z (s * t)

/-- Flow valid through `s`. -/
def Reaches (g : Background K) (z : Phase K) (s : K) : Prop :=
  FlowZ (fun _ => ham g) (sail g z) (uIcc 0 s)

/-- A sufficient condition for flow and its analytics with micropricing overhead.
Includes prefix budget, convenient for ray families. -/
structure Safe (h : ℝ) (w : Scale) (g : Background K) (z : Phase K) (s : K) : Prop where
  nonneg : 0 ≤ h
  pays : w.Pays h
  reach : Reaches g z s
  tank : ∃ (B : ℝ) (r : K) (L : K → K),
    Tank w (K.real B) r L g (track g z s) s ∧
    PrefixBudget (K.real B) L ∧ Low h (r * w.x)
  hol (t) : t ∈ Icc 0 1 → Hol g (disc h (track g z s t).1)

/-! ## Launch readiness -/

namespace Socket

/-- Transversality margin at launch (given a good metric). -/
structure Margin (h : ℝ) (d : Socket K) : Prop where
  low_det : Low h d.E.det
  pos_b : 0 < d.b
  low_b : Low h d.b
  pos_delta : 0 < d.delta
  low_delta : Low h d.delta

end Socket

namespace Guide

/-- Package launch fields for estimates (position relative to some base). -/
def probe (d : Guide K) (x₀ : K4) (ℓ : Launch K) :=
  (d.q ℓ - x₀, d.lead ℓ, d.j ℓ)

/-- Readiness for the *central* family at a point of interest and its prefixes.
No assumptions about the strip patches yet. -/
structure Ready (h : ℝ) (w : Scale) (d : Guide K) (a : Coord K) : Prop where
  wide : FairZ h a.1 (d.probe (d.q a.1))
  margin : (d.socket a.1 (d.j a.1)).Margin h
  safe : Safe h w d.g (d.start a.1 (d.j a.1)) a.2
  symm (t) : t ∈ Icc (0 : K) 1 → ∀ x ∈ disc h (d.Z (a.1, a.2*t)), (d.g x).IsSymm

end Guide

namespace Fringe

def probe (f : Fringe K) (T₀ U₀ : K) (ℓ : Launch K) :=
  (f.tile ℓ - T₀, f.base ℓ - U₀, f.tilt ℓ, f.focus ℓ, f.bias ℓ)

/-- Extra assumptions for the patches with `d` as central family. -/
structure Ready (h : ℝ) (f : Fringe K) (d : Guide K) (ℓ : Launch K) : Prop where
  wide : FairZ h ℓ (f.probe (f.tile ℓ) (f.base ℓ))
  slope (l) : l ∈ disc h ℓ →
    d.j l = grad3 f.base l + f.tilt l • grad3 f.tile l
  bias_j : d.j ℓ ⬝ᵥ f.bias ℓ = 0
  bias_tile : difZ f.tile ℓ (f.bias ℓ) = 0

end Fringe

/-! ## Rendering assumptions -/

/-- Metric modeling through a path of positions on [0,1]. -/
def MetricModels (h : ℝ) (g : Background K) (g' : Hy (Background ℝ)) (c : K → K4) : Prop :=
  ∀ t ∈ Icc (0 : K) 1, ModelsOn g g' (disc h (c t))

/-- Rendering assumption for a Guide through one target. -/
structure Guide.Models (h : ℝ) (d : Guide K) (d' : Hy (Guide ℝ)) (a : Coord K) : Prop where
  q    : ModelsOn d.q    d'.q    (disc h a.1)
  lead : ModelsOn d.lead d'.lead (disc h a.1)
  j    : ModelsOn d.j    d'.j    (disc h a.1)
  g    : MetricModels h d.g d'.g (fun t => d.Z (a.1, a.2*t))

/-- Extra modeling assumption for patches. -/
structure Fringe.Models (h : ℝ) (f : Fringe K) (f' : Hy (Fringe ℝ)) (ℓ : Launch K) : Prop where
  tile  : ModelsOn f.tile  f'.tile  (disc h ℓ)
  base  : ModelsOn f.base  f'.base  (disc h ℓ)
  tilt  : ModelsOn f.tilt  f'.tilt  (disc h ℓ)
  focus : ModelsOn f.focus f'.focus (disc h ℓ)
  bias  : ModelsOn f.bias  f'.bias  (disc h ℓ)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod
