module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm

/-!
# Bondi--Sachs radial hierarchy

This module gives the differential polynomials for evolving the radiation rectangle from
scri. Following ADS (Black hole formation with a complete exterior...), aseed
§"Solving inward from null infinity"; with a different choice of auxiliary variables,
here leading directly to a radial power-series argument. Written for an abstract
scalar algebra with differentiation to also work with formal series.

* Angular indices are `Fin 2`, tensors stored as (nested) arrays of scalars.
  In applications the angular operator will be the round covariant derivative on the
  rotation frame bundle, i.e. the horizontal frame rotations.
* `rhsB` through `rhsH`: radial/evolution RHSs.
* `Edge` and focusing laws `rhsMass`, `rhsJ`; our mass coordinate has absorbed a
  double angular divergence and j is the radial resonance of a torsion 1-form.

The equations are polynomial even off the determinant=1 surface, with the H-time equation
ensuring this determinant is preserved. A null-foliation derivation also checks Ric=0
for solutions.

We state separately:

* `SeriesAPI`: existence of a solution to the projected equations (i.e. solving high
  orders, prescribing low ones), with estimates through the impulses.
* `Canonical`: hypotheses under which the low orders are compatible too (no radial
  logarithms) and there is a vacuum spacetime. This implication is proven separately.

This separates the convergence proof from differential-geometric computations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Cassette

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff

abbrev Row (A : Type) := Fin 2 → A
abbrev Two (A : Type) := Row (Row A)
abbrev Three (A : Type) := Row (Two A)

/-- Round frame metric (identity, not pointwise multiplicative 1). -/
def rd {A : Type} [One A] [Zero A] : Two A := fun i j => if i = j then 1 else 0

def rows {A B : Type} (f : A → B) (x : Row A) : Row B := fun i => f (x i)

def flp {A : Type} (x : Two A) : Two A := fun i j => x j i

/-- Components xᵢᵢ summed. -/
def sumD {A : Type} [Add A] (x : Two A) := x 0 0 + x 1 1

def outer {A B C : Type} (f : A → B → C) (x : Row A) (y : Row B) : Two C :=
  fun i j => f (x i) (y j)

def dotR {A B C : Type} [Add C] (f : A → B → C) (x : Row A) (y : Row B) : C :=
  sumD (outer f x y)

variable {A : Type} [CommRing A]

def innerR := dotR (fun x y : A => x * y)
def mv (x : Two A) (y : Row A) := fun i => innerR (x i) y
def mm (x y : Two A) := outer innerR x (flp y)
/-- Round contraction. -/
def contract := dotR (innerR (A := A))
def adjB (x : Two A) := sumD x • (rd : Two A) - x

variable [Algebra ℝ A]

def half : A := algebraMap ℝ A (1 / 2)
def detB (x : Two A) := half * sumD (mm x (adjB x))
def symB (x : Two A) := (half : A) • (x + flp x)
/-- Tracefree projection (multiplied by det to keep it polynomial). -/
def tf (H x : Two A) :=
  detB H • symB x - (half * contract (adjB H) (symB x)) • symB H
def raise (H x : Two A) := mm (adjB H) (mm x (adjB H))

/-- Round derivatives. Direction index first. -/
class Ang (A : Type) where
  ang : A → Row A
export Ang (ang)

variable [Ang A]

def angR (x : Row A) := flp (rows ang x)
def angB (x : Two A) := flp (rows angR x)
def angT (x : Three A) := flp (rows angB x)
def divR (x : Row A) := sumD (angR x)
def divB (x : Two A) := sumD (angB x)

/-- D_i x_{ab} tested against y_{ab}. -/
def testAng (x y : Two A) : Row A := fun i => contract (angB x i) y

/-- Difference between angular and round connections; first index raised.
On shell H symmetric, det H = 1, so adjB H is the inverse. -/
def diffConn (H : Two A) : Three A :=
  let n := angB H
  let v := flp n
  let lo := (half : A) • (v + rows flp v - n)
  fun a => dotR (fun x : A => fun y : Two A => x • y) (adjB H a) lo

/-- Angular curvature scalar divided by two. Terms involving a trace of diffConn vanish on
shell, so are omitted. -/
def gauss (H : Two A) : A :=
  let g := diffConn H
  half * contract (adjB H) (rd + sumD (angT g) -
    outer contract (flp g) (rows flp (flp g)))

/-- Deformation of a 1-form. -/
def strain (H : Two A) (x : Row A) : Two A :=
  symB (angR x) - dotR (fun t : A => fun y : Two A => t • y) x (diffConn H)

/-- Divergence of a symmetric 2-tensor on shell. -/
def divSphere (H x : Two A) :=
  divB (mm (adjB H) x) - (half : A) • testAng H (raise H x)

/-! ## Equations

Let P=r∂r=−v∂v, v=1/r. Unknowns:
* H angular metric, with shear S=P H/2
* E=exp b lapse
* z (ζ) torsion, related W=z+Db
* Q shift (angular metric term r² H(dx−vQdu)²)
* y and T, trace half and tracefree parts coming from the second null form
* F optical potential (= −y + div Q/2), so radial-time metric
  −2 E du(dr+Fdu), e.g. 1/2−v for mass-one Schwarzschild
-/

structure Pack (A : Type) where
  H : Two A
  b : A
  E : A
  z : Row A
  Q : Row A
  y : A
  T : Two A

def tors (b : A) (z : Row A) := z + ang b
def packF (Q : Row A) (y : A) := -y + half * divR Q
def Pack.W (g : Pack A) := tors g.b g.z
def Pack.F (g : Pack A) := packF g.Q g.y

/-- RHS for P b. Multiply by E for P E. -/
def rhsB (H S : Two A) := half * contract (raise H S) S
/-- RHS for (P+2)ζ. -/
def rhsZ (H S : Two A) (b : A) := -(divSphere H S) - (2 : A) • ang b
/-- RHS for (P-1)Q. -/
def rhsQ (H : Two A) (E : A) (z W : Row A) :=
  E • mv (adjB H) (z + W)

def wind (H : Two A) (W : Row A) := strain H W + outer (· * ·) W W

/-- RHS for (P+1)y. -/
def rhsY (H : Two A) (E : A) (W : Row A) :=
  -(half * E) * (gauss H - contract (adjB H) (wind H W))

/-- RHS for P T. -/
def rhsT (H S : Two A) (E y : A) (W : Row A) (T : Two A) :=
  -(y • S) + contract (raise H S) T • H + E • tf H (wind H W)

/-- RHS for ∂u H, divided by v. -/
def rhsH (H S : Two A) (Q : Row A) (F : A) (T : Two A) :=
  (2 : A) • tf H (T + F • S - strain H (mv H Q))

/-! ## Boundary laws and initial radial coefficients -/

/-- Free data: shear C and half-news t (=∂u C/2), corrected mass n and resonant torsion j. -/
structure Edge (A : Type) where
  C : Two A
  t : Two A
  n : A
  j : Row A

def littleC (C : Two A) := (half : A) • divB C
def Edge.c (e : Edge A) := littleC e.C

def rhsMass (t : Two A) := -(half * contract t t)

def jLin (c : Row A) := ang (divR c) + c - divB (tf rd (angR c))

def jQuad (C t : Two A) :=
  ((3 : A) * half * half) • ang (contract C t) -
    divB (mm C t) - (half : A) • testAng C t

def rhsJ (e : Edge A) := ang e.n + jLin e.c + jQuad e.C e.t

/-- Second angular metric coefficient. -/
def Edge.H2 (e : Edge A) := (half * half * contract e.C e.C) • (rd : Two A)

/-- Second lapse coefficient. -/
def Edge.b2 (e : Edge A) := -(half * half * half * half * contract e.C e.C)

/-- Linear T coefficient. -/
def Edge.T1 (e : Edge A) :=
  ((half : A) * half) • e.C + (half * contract e.C e.t) • (rd : Two A) -
    tf rd (angR e.c)

/-! ## Smooth fields and frame rotations -/

open scoped FastInstances

/-- Columns of a frame, zeroth column = sphere direction. -/
abbrev Fr := Fin 3 → V 3

/-- Frame with orthonormal columns. -/
def Fr.Valid (R : Fr) := ∀ i j, dotProduct (R i) (R j) = if i = j then 1 else 0

/-- Independent variables for coefficients of the radial expansions.
Time, frame columns, and parameters (mass and spin tunings). -/
abbrev X := ℝ × Fr × V 4
abbrev X.u (x : X) := x.1
abbrev X.frame (x : X) := x.2.1
abbrev X.par (x : X) := x.2.2

/-- Independent variables including v. -/
abbrev Y := X × ℝ
abbrev Y.u (y : Y) := y.1.u
abbrev Y.frame (y : Y) := y.1.frame
abbrev Y.par (y : Y) := y.1.par
abbrev Y.v (y : Y) := y.2

abbrev Base := X → ℝ
abbrev Bulk := Y → ℝ

def frAng (R : Fr) (i : Fin 2) : Fr :=
  Pi.single 0 (R i.succ) - Pi.single i.succ (R 0)

instance : Ang Base where
  ang f i x := fderiv ℝ f x (0, frAng x.frame i, 0)

instance : Ang Bulk where
  ang f i y := fderiv ℝ f y ((0, frAng y.frame i, 0), 0)

def dt (f : Base) : Base := fun x => fderiv ℝ f x (1, 0)
def dt' (f : Bulk) : Bulk := fun y => fderiv ℝ f y ((1, 0), 0)
def dv (f : Bulk) : Bulk := fun y => fderiv ℝ f y (0, 1)
def P (f : Bulk) : Bulk := -(Y.v * dv f)

/-- Lift a componentwise relation to angular indices with a change of orthonormal basis:
the new iᵗʰ basis vector has components O j i in the old basis. -/
def rowsRel {B C : Type} [SMul ℝ B] [Add B] (O : Two ℝ) (r : B → C → Prop)
    (x : Row B) (y : Row C) :=
  ∀ i, r (O 0 i • x 0 + O 1 i • x 1) (y i)

structure Edge.Match {B C : Type} [SMul ℝ B] [Add B] (O : Two ℝ) (r : B → C → Prop)
    (x : Edge B) (y : Edge C) : Prop where
  C_ : rowsRel O (rowsRel O r) x.C y.C
  t : rowsRel O (rowsRel O r) x.t y.t
  n : r x.n y.n
  j : rowsRel O r x.j y.j

def OrthB (O : Two ℝ) := mm (flp O) O = rd ∧ mm O (flp O) = rd

/-- Right action on frames. -/
def turn (O : Two ℝ) (R : Fr) : Fr :=
  Fin.cons (R 0) fun i => O 0 i • R 1 + O 1 i • R 2

abbrev Edge.MatchAt (O : Two ℝ) (x x' : X) :=
  Edge.Match O (fun (f g : Base) => f x = g x')

/-- Equivariance, recording only metric variables. -/
structure Pack.MatchAt (O : Two ℝ) (x x' : Y) (g g' : Pack Bulk) : Prop where
  H : rowsRel O (rowsRel O fun (f f' : Bulk) => f x = f' x') g.H g'.H
  E : g.E x = g'.E x'
  Q : rowsRel O (fun (f f' : Bulk) => f x = f' x') g.Q g'.Q
  F : g.F x = g'.F x'

/-- Rectangles (also include parameter directions). -/
def face (t : ℝ) (x : X) := x.u < t ∧ ‖x.frame‖ < 2 ∧ ‖x.par‖ < 2
def box (t : ℝ) (y : Y) := face t y.1 ∧ |y.v| < 2 / 3

/-- Correctness hypothesis on edge data, only on orthogonal frames. -/
structure Law (e : Edge Base) (x : X) : Prop where
  symm (i j) : e.C i j x = e.C j i x
  trace : sumD e.C x = 0
  news (i j) : dt (e.C i j) x = 2 * e.t i j x
  mass : dt e.n x = rhsMass e.t x
  spin (i) : dt (e.j i) x = rhsJ e i x

/-- Input smoothness; early exactly mass-one Schwarzschild. -/
structure Seeded (e : Edge Base) : Prop where
  smoothC (i j) : ContDiff ℝ ∞ (e.C i j)
  smoothT (i j) : ContDiff ℝ ∞ (e.t i j)
  smoothN : ContDiff ℝ ∞ e.n
  smoothJ (i) : ContDiff ℝ ∞ (e.j i)
  quietC (x : X) : x.u ≤ 0 → ∀ i j, e.C i j x = 0
  quietT (x : X) : x.u ≤ 0 → ∀ i j, e.t i j x = 0
  quietN (x : X) : x.u ≤ 0 → e.n x = 1
  quietJ (x : X) : x.u ≤ 0 → ∀ i, e.j i x = 0

/-! ## Projected equations -/

structure SmoothPack (g : Pack Bulk) (y : Y) : Prop where
  H (i j) : ContDiffAt ℝ ∞ (g.H i j) y
  b : ContDiffAt ℝ ∞ g.b y
  E : ContDiffAt ℝ ∞ g.E y
  z (i) : ContDiffAt ℝ ∞ (g.z i) y
  Q (i) : ContDiffAt ℝ ∞ (g.Q i) y
  y_ : ContDiffAt ℝ ∞ g.y y
  T (i j) : ContDiffAt ℝ ∞ (g.T i j) y

def Pack.S (g : Pack Bulk) := (half : Bulk) • rows (rows P) g.H

structure Line (f : Bulk) (x : X) (a b : ℝ) : Prop where
  val : f (x, 0) = a
  d1 : dv f (x, 0) = b

structure Quad (f : Bulk) (x : X) (a b c : ℝ) : Prop extends Line f x a b where
  d2 : dv (dv f) (x, 0) = 2 * c

structure Low (e : Edge Base) (g : Pack Bulk) (x : X) : Prop where
  H (i j) : Quad (g.H i j) x (rd i j) (e.C i j x) (e.H2 i j x)
  b : Quad g.b x 0 0 (e.b2 x)
  E : Quad g.E x 1 0 (e.b2 x)
  z (i) : Quad (g.z i) x 0 (e.c i x) (e.j i x)
  Q (i) : Line (g.Q i) x 0 (-(e.c i x))
  y : Line g.y x (-half) (e.n x)
  T (i j) : Line (g.T i j) x (e.t i j x) (e.T1 i j x)

def linearAt (y : Y) (f : Bulk) :=
  f y = f (y.1, 0) + y.v * dv f (y.1, 0)
def quadraticAt (y : Y) (f : Bulk) :=
  f y = f (y.1, 0) + y.v * dv f (y.1, 0) + y.v ^ 2 * (dv (dv f) (y.1, 0) / 2)

/-- Solve above the possible resonances. The residuals left are just their own
low-order Taylor polynomials in v. -/
structure High (g : Pack Bulk) (y : Y) : Prop where
  H (i j) : quadraticAt y (dt' (g.H i j) - Y.v * rhsH g.H g.S g.Q g.F g.T i j)
  b : quadraticAt y (P g.b - rhsB g.H g.S)
  E : quadraticAt y (P g.E - g.E * rhsB g.H g.S)
  z (i) : quadraticAt y (P (g.z i) + 2 * g.z i - rhsZ g.H g.S g.b i)
  Q (i) : linearAt y (P (g.Q i) - g.Q i - rhsQ g.H g.E g.z g.W i)
  y_ : linearAt y (P g.y + g.y - rhsY g.H g.E g.W)
  T (i j) : linearAt y (P (g.T i j) - rhsT g.H g.S g.E g.y g.W g.T i j)

structure Still (g : Pack Bulk) (y : Y) : Prop where
  H (i j) : g.H i j y = rd i j
  E : g.E y = 1
  Q (i) : g.Q i y = 0
  F : g.F y = half - y.v

structure SeriesResult (t : ℝ) (e : Edge Base) (g : Pack Bulk) : Prop where
  smooth {y} : box t y → SmoothPack g y
  low {x} : face t x → Low e g x
  high {y} : box t y → High g y
  still {y} : box t y → y.u ≤ 0 → Still g y

/-- Hypotheses used when converting the projected equations to vacuum. -/
structure Canonical (t : ℝ) (e : Edge Base) (g : Pack Bulk) : Prop
    extends SeriesResult t e g, Seeded e where
  pos : 0 < t
  law {x} : face t x → x.frame.Valid → Law e x
  turn (O : Two ℝ) : OrthB O →
    ∀ u v (R : Fr) p, box t ((u, R, p), v) → R.Valid →
      Pack.MatchAt O ((u, R, p), v) ((u, turn O R, p), v) g g

/-! ## Angular word majorants

Finite-band angular estimates using all words in rotation generators and partials,
with a Bernstein weight: degree n permits growth like n^m in the m-th derivative.
Products add degrees. We include parameter and time derivatives too with radii;
for those derivatives we need not assume any analyticity, since estimates use only
finitely many of them at a time — one can pick radii according to that number. -/

inductive Letter
| clock
| par (i : Fin 4)
| frame (i j : Fin 3)
| ray (i : Fin 2)

def Letter.apply (i : Letter) (f : Base) : Base :=
  match i with
  | .clock => dt f
  | .par k => fun x => fderiv ℝ f x (0, 0, Pi.single k 1)
  | .frame k j => fun x => fderiv ℝ f x (0, Pi.single k (Pi.single j 1), 0)
  | .ray k => ang f k

def Letter.order : Letter → ℕ
  | .clock | .par _ => 1
  | .frame .. | .ray _ => 0

structure Test where
  depth : ℕ
  dc : ℝ
  dp : ℝ

def Test.weight (a : Test) : Letter → ℝ
  | .clock => a.dc
  | .par _ => a.dp
  | .frame .. | .ray _ => 1

/-- Use scaled generators, applying in list order. -/
def Test.read (a : Test) : List Letter → Base → Base
  | [], f => f
  | i :: w, f => a.read w (a.weight i • i.apply f)

/-- n is the allowed bandwidth. -/
def Test.Bound (a : Test) (x : X) (f : Base) (n size : ℝ) :=
  ∀ w : List Letter, (w.map Letter.order).sum ≤ a.depth →
    |a.read w f x| ≤ size * n ^ w.length

/-- Rescaled ordinary jet norm, no rotations. -/
def Test.norm (a : Test) (y : Y) (f : Bulk) :=
  jnorm a.depth (fun z : Y => f (y + ((a.dc * z.u, z.frame, a.dp • z.par), z.v))) 0

/-- Tests through an interval [0, u]. Clock weight may vary, time antiderivative costs
measured by a growing profile L with derivative ℓ. -/
structure Budget where
  κ : ℝ
  depth : ℕ
  dc : ℝ → ℝ
  dp : ℝ
  ε : ℝ
  L : ℝ → ℝ
  ℓ : ℝ → ℝ
  a : ℝ → ℝ

def Budget.test (b : Budget) (u : ℝ) : Test := ⟨b.depth, b.dc u, b.dp⟩
def Budget.s (b : Budget) (u : ℝ) := b.ℓ u * b.ε

structure Budget.OkAt (b : Budget) (u : ℝ) : Prop where
  ℓ : 1 ≤ b.ℓ u
  deriv : HasDerivAt b.L (b.ℓ u) u
  range : b.L u ∈ Icc 0 b.κ
  small : b.s u ≤ b.κ ^ 2
  clock0 : 0 ≤ b.dc u
  clock : b.dc u * b.ℓ u ≤ b.κ
  news : b.a u ∈ Icc 0 (b.ℓ u)
  cross : b.a u * b.s u ≤ 1

structure Budget.Ok (b : Budget) (u : ℝ) : Prop where
  pos : 0 < b.κ
  eps : 0 ≤ b.ε
  dp : 0 ≤ b.dp
  point : ∀ z ∈ Icc 0 u, b.OkAt z

structure EdgeBound (M : ℝ) (e : Edge Base) (b : Budget) (x : X) : Prop where
  shear (i j) : (b.test x.u).Bound x (e.C i j) 32 (M * b.s x.u)
  news (i j) : (b.test x.u).Bound x (e.t i j) 32 (M * b.a x.u)
  mass : (b.test x.u).Bound x e.n 32 M
  spin (i) : (b.test x.u).Bound x (e.j i) 32 (M * Real.sqrt (b.s x.u))
  strain (i j) : (b.test x.u).Bound x (symB (angR e.j) i j) 32 (M * b.s x.u)

/-- For convergence and smoothness. For each order there is one budget working through
the box, with weights in time and parameter bounded below away from zero. -/
structure Runs (M k t : ℝ) (e : Edge Base) : Prop extends Seeded e where
  pos : 0 < t
  all (j : ℕ) : ∃ b : Budget, b.depth = j ∧ b.κ ≤ k ∧ b.Ok t ∧
    0 < b.dp ∧ (∃ h : ℝ, 0 < h ∧ ∀ u ∈ Icc 0 t, h ≤ b.dc u) ∧
    ∀ x : X, 0 ≤ x.u → face t x → EdgeBound M e b x

def liftBase (f : Base) : Bulk := fun y => f y.1

structure PackBound (K : ℝ) (e : Edge Base) (g : Pack Bulk) (b : Budget) (y : Y) : Prop where
  H (i j) : (b.test y.u).norm y (g.H i j - rd i j) ≤ K * b.s y.u
  E : (b.test y.u).norm y (g.E - 1) ≤ K * b.s y.u
  Q (i) : (b.test y.u).norm y (g.Q i + Y.v * liftBase (e.c i) +
    algebraMap ℝ Bulk (2 / 3) * Y.v ^ 2 * liftBase (e.j i)) ≤ K * b.κ * b.s y.u
  F : (b.test y.u).norm y (g.F - (half - Y.v * liftBase e.n)) ≤ K * b.s y.u

/-- Relate two rectangles up to a given time. -/
def FrameRelation (f : X → X) (O : Two ℝ) (t : ℝ) (p : V 4)
    (e e' : Edge Base) : Prop :=
  ∀ u (R : Fr), u < t → Edge.MatchAt O (u, R, p) (f (u, R, p)) e e'

def reframe (A : V 3 →ₗ[ℝ] V 3) (O : Two ℝ) (p : V 4) (x : X) : X :=
  (x.u, fun i => A (turn O x.frame i), p)

/-- Construct Bondi rectangles. We give the solution operator as part of the statement,
so that its causality in retarded time (a special case of `equiv`) and equivariance can
both be used across different inputs and on sub-intervals.

`estimate` may use any convenient admissible test budget along the relevant segment in
u. Here `PackBound` includes a more precise expansion of the shift than of e.g. H; we will
need it down to the onset of the precursor. -/
structure SeriesEngine where
  solve : Edge Base → Pack Bulk
  k : ℝ → ℝ
  K : ℝ → ℕ → ℝ
  k_pos (M : ℝ) : 1 ≤ M → 0 < k M
  result {M t : ℝ} {e : Edge Base} : 1 ≤ M → Runs M (k M) t e →
    SeriesResult t e (solve e)
  estimate {M t : ℝ} {e : Edge Base} : 1 ≤ M → Runs M (k M) t e →
    ∀ y : Y, 0 ≤ y.u → box t y →
    ∀ b : Budget, b.κ ≤ k M → b.Ok y.u →
      (∀ u ∈ Icc 0 y.u, EdgeBound M e b (u, y.frame, y.par)) →
      PackBound (K M b.depth) e (solve e) b y
  equiv {M t : ℝ} {e e' : Edge Base} : 1 ≤ M →
    Runs M (k M) t e → Runs M (k M) t e' →
    ∀ A O p p', OrthB O → FrameRelation (reframe A O p') O t p e e' →
    ∀ y : Y, y.par = p → box t y → box t (reframe A O p' y.1, y.v) →
      Pack.MatchAt O y (reframe A O p' y.1, y.v) (solve e) (solve e')

class SeriesAPI : Prop where
  engine : Nonempty SeriesEngine

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Cassette
