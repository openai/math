module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllAxialK
public import Mathlib.LinearAlgebra.CrossProduct
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Core

/-!
# G iteration: Yang-Mills gauge at the wall

Here are the operators we use for solving in a collar of the wall.
We use Cauchy data there depending on the wall TT tensor; these are
regular data in this gauge.

We include the formulas for our TT potential (a slight addition to the black-hole manuscript).

All in zoom calculus. Spacetime coordinates (our "body" coordinates)
are a time t and three space coordinates in which χ is ordinary radius
and the wall has radius π/2. Conformal factor Ω=cos χ.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
open scoped Matrix

abbrev Col (n : ℕ) (α : Type) := Fin n → α
abbrev Sq (n : ℕ) (α : Type) := Matrix (Fin n) (Fin n) α

def evenM {n : ℕ} {α : Type} [Field α] (A : Sq n α) : Sq n α :=
  (2 : α)⁻¹ • (A + Aᵀ)

/-- Marker convention: display time = `rate` times t; display angle =
rotate body angle, with angular velocity `spin` (about the last axis). -/
structure Drum (α : Type) where
  rate : α
  spin : α

variable [Zoom]

open AxK

def z (x : KV 4) : K := K.pi/2 - srad x
def omega (x : KV 4) : K := K.cos (srad x)

def zR (x : V 4) : ℝ := Real.pi/2 - Ax.srad x
def omegaR (x : V 4) : ℝ := Real.cos (Ax.srad x)

/-! ## The empty reference metric -/

section Reference
variable {α : Type} [Field α]

/-- Generator of axial rotations. -/
def rotGen : Sq 3 α :=
  Matrix.of (vec3 (vec3 0 (-1) 0) (vec3 1 0 0) 0)

def Drum.turn (d : Drum α) : Sq 3 α :=
  d.spin • rotGen

/-- dt in display variables -/
def Drum.dtime (d : Drum α) : Col 4 α :=
  vec4 d.rate 0 0 0

/-- dN in co-rotating frame. -/
def Drum.dangleAlg (d : Drum α) (r : α) (n : Col 3 α) :
    Matrix (Fin 3) (Fin 4) α :=
  let q : Sq 3 α := 1 - Matrix.vecMulVec n n
  Matrix.of fun i => Fin.cons ((d.turn *ᵥ n) i) (fun j => q i j / r)

/-- `-dt²+dχ²+sin²(χ)dN²`. -/
def Drum.reference (d : Drum α) (r s : α) (n : Col 3 α) (dr : Col 4 α) :
    Sq 4 α :=
  let L := d.dangleAlg r n
  Matrix.vecMulVec dr dr - Matrix.vecMulVec d.dtime d.dtime + s^2 • (Lᵀ * L)

end Reference

def Drum.dangle (d : Drum K) (x : KV 4) : KMat 3 4 :=
  d.dangleAlg (srad x) (sdir x)

def Drum.blank (d : Drum K) (x : KV 4) : Sq 4 K :=
  d.reference (srad x) (K.sin (srad x)) (sdir x) (dr x)

def Drum.blankR (d : Drum ℝ) (x : V 4) : Sq 4 ℝ :=
  d.reference (Ax.srad x) (Real.sin (Ax.srad x)) (sp (Ax.dr x)) (Ax.dr x)

/-! ## Ward-compatible wall data

Here a triple (a,V,W) codes the components

* 00: a;
* 0A: V;
* AB: W plus (a/2) times the sphere metric.

These are components with respect to **display** time and angles.
Spatial entries use tangent vectors written as Euclidean 3-vectors,
given as components in the **rotating** axes, and W is tangential,
tracefree. We calculate on cylinder fields by taking them to be
functions of spacetime: at each fixed radius we have one cylinder.
All derivatives below are intrinsic (tangential).
-/

abbrev Facet (α : Type) := α × Col 3 α × Sq 3 α

namespace Wall

/-- Projection to sphere tangent. -/
def roundQ (x : KV 4) : Sq 3 K :=
  1 - Matrix.vecMulVec (sdir x) (sdir x)

/-- Display time vector. -/
def tick (d : Drum K) (x : KV 4) : KV 4 :=
  d.rate⁻¹ • (dt - d.spin • axis x)

/-- Tangent frames for the unit sphere (projected Euclidean basis). -/
def tangent (x : KV 4) (i : Fin 3) : KV 4 :=
  ktx 0 (srad x • (roundQ x i))

def grad (f : KV 4 → K) (x : KV 4) : KV 3 :=
  fun i => difZ f x (tangent x i)

/-- Angular divergence, on tangential fields. -/
def divV (f : KV 4 → KV 3) (x : KV 4) : K :=
  ∑ i, difZ f x (tangent x i) i

/-- Angular divergence, on tangential fields. -/
def divM (f : KV 4 → Sq 3 K) (x : KV 4) : KV 3 :=
  roundQ x *ᵥ ∑ i, difZ f x (tangent x i) i

def tf (x : KV 4) (m : Sq 3 K) : Sq 3 K :=
  let h := evenM (roundQ x * m * roundQ x)
  h - (h.trace/2) • roundQ x

def stretch (f : KV 4 → KV 3) (x : KV 4) : Sq 3 K :=
  tf x (Matrix.of fun i => difZ f x (tangent x i))

def starGrad (f : KV 4 → K) (x : KV 4) : KV 3 :=
  crossProduct (sdir x) (grad f x)

/-- Nonnegative sign Laplacian -/
def lap (f : KV 4 → K) : KV 4 → K :=
  - divV (grad f)

def lapTwo (f : KV 4 → K) : KV 4 → K :=
  lap f - (2 : K) • f

variable (d : Drum K)

def dot (f : KV 4 → K) (x : KV 4) : K :=
  difZ f x (tick d x)

def dotV (f : KV 4 → KV 3) (x : KV 4) : KV 3 :=
  difZ f x (tick d x) + d.rate⁻¹ • (d.turn *ᵥ f x)

def dotM (f : KV 4 → Sq 3 K) (x : KV 4) : Sq 3 K :=
  difZ f x (tick d x) + d.rate⁻¹ • (d.turn * f x - f x * d.turn)

structure TTAt (f : KV 4 → Facet K) (x : KV 4) : Prop where
  tangent : roundQ x *ᵥ (f x).2.1 = (f x).2.1
  tf : tf x (f x).2.2 = (f x).2.2
  energy : dot d (fun y => (f y).1) x = divV (fun y => (f y).2.1) x
  momentum : dotV d (fun y => (f y).2.1) x =
    divM (fun y => (f y).2.2) x + (2 : K)⁻¹ • grad (fun y => (f y).1) x

/-- Tensor in body coordinates. -/
def dress (x : KV 4) (t : Facet K) : Sq 4 K :=
  let L := d.dangle x
  let v := Lᵀ *ᵥ t.2.1
  t.1 • Matrix.vecMulVec d.dtime d.dtime +
    Matrix.vecMulVec d.dtime v + Matrix.vecMulVec v d.dtime +
    Lᵀ * (t.2.2 + (t.1/2) • roundQ x) * L

end Wall

/-- Fields for making wall TT data. The two scalar potentials A,B and
a tensor potential P used for the hard waves. -/
abbrev Potential (α : Type) := (α × α) × Sq 3 α

/-- Energy, spin parameters (normalization as in `Wall.central`). -/
abbrev Charges (α : Type) := α × Col 3 α

namespace Wall

variable (d : Drum K)

def central (c : Charges K) (x : KV 4) : Facet K :=
  let j := ksp (rot (-(d.spin * x 0)) (ktx 0 c.2))
  (c.1, crossProduct (sdir x) j, 0)

/-- Scalar potentials. -/
def soft (A B : KV 4 → K) (x : KV 4) : Facet K :=
  let u := -lapTwo (dot d A)
  let v := lapTwo B
  let p := (2 : K) • dot d (dot d A) + lap A
  let q := (-2 : K) • dot d B
  (lap (lapTwo A) x, grad u x + starGrad v x, stretch (grad p + starGrad q) x)

/-- A third order TT potential. Unlike `soft`, this can give any principal
polarization at a temporal covector. The third display-time derivative
goes in the tracefree spatial slots.

To see the recipe, let `P` denote the projected potential and
`j=div div P`. One has `div div (stretch(div P) - P) = - lap j / 2`
(nonnegative-sign laplacian). -/
def hard (raw : KV 4 → Sq 3 K) (x : KV 4) : Facet K :=
  let P := fun y => tf y (raw y)
  let j := divV (divM P)
  let Y := dotM d (dotM d P) - stretch (divM P) + P
  (dot d j x, divM Y x + (2 : K)⁻¹ • grad j x, dotM d Y x)

def make (c : Charges K) (f : KV 4 → Potential K) : KV 4 → Facet K :=
  central d c + soft d (fun x => (f x).1.1) (fun x => (f x).1.2) +
    hard d (fun x => (f x).2)

/-- Wall TT data -/
def stress (c : Charges K) (f : KV 4 → Potential K) (x : KV 4) : Sq 4 K :=
  dress d x (make d c f x)

end Wall

/-! ## The Yang-Mills reduction

We use a Cartan connection in an empty-space frame. The bundle we take
it on has rank 5 and signature (-,-,+,+,+); one may also view it as on
a bundle of rank 6 with an extra positive dimension. In the frame we use,
which rotates with display time in the first two indices, and also
rotates according to the marker convention for angles, the empty-space
connection has only a `dt` component, constant. We work with the
difference from the empty-space connection.
-/

/-- A connection value. -/
abbrev Paint (α : Type) := Fin 4 → Sq 5 α

namespace Drum

def form {α : Type} [Field α] : Sq 5 α :=
  Matrix.diagonal fun i => if i.val < 2 then -1 else 1

def sk {α : Type} [Field α] (a : Sq 5 α) : Sq 5 α :=
  (2 : α)⁻¹ • (a - form * aᵀ * form)

def skew {α : Type} [Field α] (a : Paint α) : Paint α :=
  fun i => sk (a i)

def pair (u v : KV 5) : K := u ⬝ᵥ (form *ᵥ v)

def wedge (u v : KV 5) : Sq 5 K :=
  (Matrix.vecMulVec u v - Matrix.vecMulVec v u) * form

def X (x : KV 4) : KV 5 :=
  ktx 1 (ktx 0 (K.sin (srad x) • sdir x))

variable (d : Drum K)

/-- Constant connection, dt component. -/
def drift : Sq 5 K :=
  let rows := fun i => ktx 0 (ktx 0 (d.turn i))
  Matrix.of <| Fin.cons (ktx 0 (ktx (-d.rate) 0))
              (Fin.cons (ktx d.rate 0) rows)

def primer : Paint K :=
  fun i => dt i • d.drift

def coframe (x : KV 4) (a : Paint K) (i : Fin 4) : KV 5 :=
  difZ X x (Pi.single i 1) + (d.primer i + a i) *ᵥ X x

/-- Compact metric of a connection (at a point). -/
def fabricAt (x : KV 4) (a : Paint K) : Sq 4 K :=
  Matrix.of fun i j =>
    pair (d.coframe x a i) (d.coframe x a j) +
      difZ omega x (Pi.single i 1) * difZ omega x (Pi.single j 1)

def fabric (A : KV 4 → Paint K) (x : KV 4) : Sq 4 K :=
  d.fabricAt x (A x)

/-- Wall Neumann datum for a given TT value (in body coordinates). -/
def slope (x : KV 4) (tau : Sq 4 K) : Paint K :=
  fun i =>
    let h := (d.blank x)⁻¹ * tau
    (3/2 : K) • wedge (X x) (∑ j, h j i • d.coframe x 0 j)

def initial (c : Charges K) (f : KV 4 → Potential K) (x : KV 4) : Paint K :=
  d.slope x (Wall.stress d c f x)

/-- Cauchy condition. -/
def CauchyAt (c : Charges K) (f : KV 4 → Potential K)
    (A : KV 4 → Paint K) (x : KV 4) : Prop :=
  A x = 0 ∧ difZ A x (-dr x) = d.initial c f x

/-- Christoffels. -/
def gamma (g : KV 4 → Sq 4 K) (x : KV 4) : Fin 4 → Fin 4 → Fin 4 → K :=
  EE.christ (g x)⁻¹ (fun i => difZ g x (Pi.single i 1))

def comm (p q : Sq 5 K) : Sq 5 K :=
  p * q - q * p

/-- Covariant derivative w.r.t. the empty background. -/
def backdrop (A : KV 4 → Paint K) (x : KV 4) (i j : Fin 4) : Sq 5 K :=
  difZ A x (Pi.single i 1) j + comm (d.primer i) (A x j) -
    ∑ p, gamma d.blank x p i j • A x p

def curvature (A : KV 4 → Paint K) (x : KV 4) (i j : Fin 4) : Sq 5 K :=
  d.backdrop A x i j - d.backdrop A x j i + comm (A x i) (A x j)

def div (A : KV 4 → Paint K) (x : KV 4) : Sq 5 K :=
  ∑ i, ∑ j, (d.fabric A x)⁻¹ i j • d.backdrop A x i j

def gauge (ink : KV 4 → Sq 5 K) (A : KV 4 → Paint K) (x : KV 4) : Sq 5 K :=
  d.div A x - z x ^ 3 • sk (ink x)

def cov (A : KV 4 → Paint K) (f : KV 4 → Sq 5 K) (x : KV 4) : Paint K :=
  fun i => difZ f x (Pi.single i 1) + comm (d.primer i + A x i) (f x)

def yang (A : KV 4 → Paint K) (x : KV 4) : Paint K :=
  let F := d.curvature A
  let g := d.fabric A
  fun c => ∑ i, ∑ j, (g x)⁻¹ i j •
    (d.cov A (fun y => F y j c) x i -
      (∑ p, gamma g x p i j • F x p c) -
      (∑ p, gamma g x p i c • F x j p))

/-- The reduced Yang-Mills wave operator. -/
def wave (ink : KV 4 → Sq 5 K) (A : KV 4 → Paint K) (x : KV 4) : Paint K :=
  d.yang A x + d.cov A (d.gauge ink A) x

end Drum

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
