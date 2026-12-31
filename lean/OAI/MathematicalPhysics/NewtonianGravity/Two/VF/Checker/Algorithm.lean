module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.VF.BVPData
public import OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Poly

/-!
# Algorithm for the fold computation

See `../ValSpec` (goal of the computation), `../System` (equations),
`../BVPData` (what we have to check to validate a BVP) and
`../Poly` (polynomial arithmetic).

We cover the `(m, y)` parameter rectangle with cells. On each cell
we use one BVP certificate, parametric in the two cell variables
(throughout, polynomial variables run from -1 to 1 unless specified).

The checks here are local:

* Each **segment** gives one panel of the BVP. The main tests here
  will ensure the per-panel bounds, notably on the forcing in
  variation of constants. We also check each joint (involving two
  segments).
* The **bridge** and the first segment on each side give us the
  additional data for joining at the seam.

Together with a density test and some logic for joining segments
and covering the rectangle, these are all the algorithms we need for
verification. When doing the checks in kernel we work a segment at
a time for manageable memory usage.

Arithmetic:

* Use the same fixed-point units as in the polynomial arithmetic.
  E.g. radii are nonnegative, represented by naturals.
* `Bound` is a bound on magnitude (jet norm), optionally invalid.
  We often use bounds entrywise for vectors and matrices.
* Input polynomials (`Packed`) have exact semantics, used to specify
  the BVP data. Whereas `Poly` is for polynomial enclosures: e.g.
  we can resize an enclosure to lower degree and still enclose
  the same data, at the cost of an error term.
* The variables, in order: two cell variables, `s`, `t`, `h`. In
  the polynomial arithmetic, `s` runs through the open unit disk,
  and `h` is a nilpotent jet (possibly minus the canonical one, so
  we can also use a segment "flipped"). In actual BVP data we have
  to evaluate at `h` plus a tiny perturbation; thus we pad input
  enclosures by 1 unit of error.
* We don't have to test success at every step. E.g., if a polynomial
  sum passes `ok`, we know its inputs did as well.
-/

@[expose] public section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Checker

open OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Kronecker (scale)

variable {α : Type} {b : Box}

abbrev Index := Fin 7

/-! ### Small vectors and matrices -/

def all7 (f : State Bool) :=
  f 0 && f 1 && f 2 && f 3 && f 4 && f 5 && f 6

def sum7 [Add α] (v : State α) :=
  v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6

def mv [Add α] [Mul α] (A : Mat α) (v : State α) : State α :=
  fun i ↦ sum7 fun j ↦ A i j * v j

def mm [Add α] [Mul α] (A B : Mat α) : Mat α :=
  fun i j ↦ sum7 fun k ↦ A i k * B k j

def idSub [Sub α] [Zero α] [One α] (A : Mat α) : Mat α :=
  fun i j ↦ (if i = j then 1 else 0) - A i j

/-! ### Bounds -/

/-- Rounded-up product in fixed point. -/
def prodUp (x y : ℕ) := x * y / scale + 1

/-- Bound on the norm in fixed-point units, to be used if `ok`. -/
structure Bound where
  val : ℕ
  ok : Bool

def Bound.lit (x : ℕ) : Bound := ⟨x, true⟩

def lits (x : State ℕ) : State Bound := fun i ↦ .lit (x i)

instance : Add Bound := ⟨fun x y ↦ ⟨x.val + y.val, x.ok && y.ok⟩⟩

instance : Mul Bound := ⟨fun x y ↦ ⟨prodUp x.val y.val, x.ok && y.ok⟩⟩

def cap (p : Poly b) : Bound := ⟨p.mag, p.ok⟩

def entries (A : Mat (Poly b)) : Mat Bound := fun i j ↦ cap (A i j)

/-- Check inclusion with factor η = 65535/65536. -/
def Bound.inside (x : Bound) (r : ℕ) : Bool :=
  x.ok && Nat.ble (65536 * x.val) (65535 * r)

def inside (x : State Bound) (r : State ℕ) : Bool :=
  all7 fun i ↦ (x i).inside (r i)

/-! ### Input polynomials -/

def source (p : Packed b) := p.poly.pad 1

def sourceDt (p : Packed b) := p.dt.pad 1

/-- For dependence on masses only. -/
def mass (b : Box) : Box := ⟨b.m, b.y, 1, 1⟩

/-- For interpreting an input polynomial (in a mass-only box) at h=0. -/
def massPart (p : Packed b) : Poly b :=
  p.poly.slice false

/-! ### Cell -/

/-- Polynomial edge `y = f(m)`: coefficients in increasing powers
of `4*m-1`, signed fixed point. -/
abbrev Edge := List ℤ

def Edge.eval [Add α] [Sub α] [Mul α] [Zero α] [One α]
    (f : Edge) (lit : ℕ → α) (m : α) :=
  let a := m + m
  let x := a + a - 1
  f.foldr (fun n v ↦ lit n.toNat - lit (-n).toNat + v * x) 0

def xBox : Box := ⟨19, 1, 1, 1⟩
def xyBox : Box := ⟨19, 23, 1, 1⟩

abbrev Hints (b : Box) := ℕ → Packed b

/-- The first two polynomial variables parametrize the cell.
We warp first `m`, covering the full interval [0, 1/2],
then `y`, covering from `lower` to `upper` (edges evaluated
at `m`); see `chart`, `Sound`. No need to check that
the image doesn't extend beyond the cell. -/
structure Cell where
  lower : Edge
  upper : Edge
  warpM : Packed xBox
  warpY : Packed xyBox
  hints : Hints xyBox

namespace Cell

/-- Evaluator for map with given values at ±1. -/
def chart (l r w x : Poly b) :=
  (l * (1 - x) + r * (1 + x)).half + (1 - x * x) * w

variable (c : Cell)

def modelPoly : Model (Poly xyBox) :=
  letI := Poly.ops c.hints
  let m := (chart (.lit 0) (.lit (scale / 2)) (massPart c.warpM) .varM).resize xyBox
  let l := c.lower.eval Poly.lit m
  let r := c.upper.eval Poly.lit m
  model m (chart l r (massPart c.warpY) .varY)

def q (b : Box) : Model (Poly b) := fun i ↦ (c.modelPoly i).resize b

def eqm (b : Box) : State (Poly b) :=
  letI := Poly.ops (b := b) (fun _ ↦ ⟨0⟩)
  equilibrium (c.q b)

end Cell

/-! ### Lanes

For one lane we need upper bounds on `exp(2a)` and `phi(a)`, where a
is a signed rate. Use doubling, starting with an upper bound e (a
hint) on the exponential at short duration. A sufficient condition
for `exp(x) ≤ e` is `e*(1-x) > 1` (e nonnegative).
-/

namespace Flow

def levels := 24

/-- Bounds starting at short duration. -/
def grow (e : ℕ) : ℕ → ℕ × ℕ
  | 0 => (e, 2 * max scale e)
  | n+1 =>
    let p := grow e n
    -- phi(2a) = phi(a)*(1+exp(2a))/2
    (prodUp p.1 p.1, prodUp p.2 ((scale + p.1) / 2 + 1))

def shortTime := 2 * scale / (2 ^ levels)

def test (a : Poly b) (e input output force : ℕ) : Bool :=
  (Poly.lit e * (1 - Poly.lit shortTime * a) - 1).pos &&
  let p := grow e levels
  Nat.ble (prodUp p.1 input + prodUp p.2 force) output

end Flow

/-- Lane assignment: 0 unstable, others stable (i.e., backward vs
forward propagation; we don't test the sign of the rate). -/
def stable (i : Index) := decide (i ≠ 0)

/-! ### Segments -/

/-- Input for one panel.

* Two box sizes: high for checking the defect, low for linear
  algebra and the secant calculation.
* Forcing, radii and rates as in `Panel` (`radius` taken as max of
  left/right). `r` bounds the error in state coordinates.
* Approximate solution X is equilibrium plus `dx` (dx ignored for a tail panel).
* `p` is the frame P; `inv` approximates its inverse.
* `defect`: bounds claimed for the high-degree test.
* `exp`: hints for scalar exponentials.
-/
structure Segment where
  hi : Box
  lo : Box
  tail : Bool
  dt : Packed (mass hi)
  rate : State (Packed (mass lo))
  left : State ℕ
  right : State ℕ
  force : State ℕ
  r : State ℕ
  defect : State ℕ
  exp : State ℕ
  dx : State (Packed hi)
  hints : Hints hi
  p : Mat (Packed lo)
  inv : Mat (Packed lo)

/-- Reuse the high-degree hints by resizing. For secants of square
roots we need auxiliary hints (here always the hint with index 1).
No need for resizing to succeed: we're just extracting new hints. -/
@[implicit_reducible]
def secantOps (b : Box) {a : Box} (hints : Hints a) : Ops (AD Index b) :=
  let h i := ((hints i).poly.resize b).center
  AD.ops h (fun _ ↦ h 1)

namespace Segment

variable (c : Cell) (l : Segment)

def radius (i) := max (l.left i) (l.right i)

def delta (i : Index) : Poly l.hi := cond l.tail 0 (source (l.dx i))

def dX (i : Index) : Poly l.hi := cond l.tail 0 (sourceDt (l.dx i))

def P : Mat (Poly l.lo) := fun i j ↦ source (l.p i j)

def dP : Mat (Poly l.lo) := fun i j ↦ sourceDt (l.p i j)

def Q : Mat (Poly l.lo) := fun i j ↦ source (l.inv i j)

def dur := massPart l.dt

def lam (i) := massPart (l.rate i)

def laneTest (i) :=
  Nat.ble 1 (l.left i) && Nat.ble 1 (l.right i) &&
    Flow.test (cond (stable i) (l.lam i) (-l.lam i)) (l.exp i)
      (cond (stable i) (l.left i) (l.right i))
      (cond (stable i) (l.right i) (l.left i))
      (l.force i)

/-- Inverse enclosure test, scalar lanes, basic checks. The last check
shows P invertible and maps frame-coordinate bounds to state bounds:
if `P e` is in `radius`, then `e` is in `r`. -/
def basic : Bool :=
  l.hi.ok && l.lo.ok && l.dur.pos && (all7 fun i ↦ Nat.ble 1 (l.r i)) &&
    all7 l.laneTest &&
    inside (mv (entries l.Q) (lits l.radius) +
      mv (entries (idSub (mm l.Q l.P))) (lits l.r)) l.r

def approx : State (Poly l.hi) := c.eqm l.hi + l.delta

def residual : State (Poly l.hi) :=
  letI := Poly.ops l.hints
  fun i ↦ l.dur.resize l.hi * rhs (c.q l.hi) (l.approx c) i - l.dX i

/-- High-degree check of defect `dt * rhs(X) - X'`, also positivity
of first state coordinate (real part) on the tube. -/
def high : Bool :=
  ((l.approx c 0).pad (l.r 0)).pos &&
    inside (fun i ↦ cap (l.residual c i)) l.defect

/-- Enclose a secant matrix for rhs on the tube. -/
def linearize : State (AD Index l.lo) :=
  letI := secantOps l.lo l.hints
  let x i := c.eqm l.lo i + (l.delta i).resize l.lo
  rhs (fun i ↦ .const (c.q l.lo i))
    (fun i ↦ .seed ((x i).pad (l.r i)) i)

/-- `E = P' + P * (dt * secant matrix) - λP`. -/
def E : Mat (Poly l.lo) :=
  let a : Mat (Poly l.lo) := fun i j ↦ l.dur.resize l.lo * (l.linearize c i).d j
  fun i j ↦ l.dP i j + mm l.P a i j - (l.lam i).resize l.lo * l.P i j

/-- Check forcing: it is `P * defect + E * e` with e in `r`. -/
def forcing : Bool :=
  (all7 fun i ↦ (l.linearize c i).val.ok) &&
    inside (mv (entries l.P) (lits l.defect) +
      mv (entries (l.E c)) (lits l.r)) l.force

/-! ### Joints -/

def edgeDelta (right : Bool) (i) := (l.delta i).edge right

def edgeP (right : Bool) : Mat (Poly l.lo.edge) :=
  fun i j ↦ (l.P i j).edge right

/-- Common box. -/
def union (a b : Box) : Box :=
  ⟨max a.m b.m, max a.y b.y, max a.s b.s, max a.t b.t⟩

def difference {a b : Box} (p : Poly a) (q : Poly b) : Bound :=
  cap (p.resize (union a b) - q.resize (union a b))

/- At a joint, we allow matching frame coordinates up to a signed
permutation of stable lanes. Specifically we use identity except
when leaving a tail segment: there we allow a quarter turn of the
spiral. (So we can use a single repeated panel, with two frame rows
roughly following a quarter turn of the limiting linearized dynamics.) -/

def matchIndex (i : Index) : Index :=
  cond l.tail (if i = 1 then 2 else if i = 2 then 1 else i) i

def matchSign [Neg α] (i : Index) (x : α) :=
  if l.tail ∧ i = 1 then -x else x

variable (n : Segment)

def jumpX (i) := difference (l.edgeDelta true i) (n.edgeDelta false i)

def jumpP : Mat Bound :=
  fun i j ↦ difference (n.edgeP false i j) (l.matchSign i (l.edgeP true (l.matchIndex i) j))

def jump : State Bound :=
  mv (entries (n.edgeP false)) (l.jumpX n) + mv (l.jumpP n) (lits l.r)

/-- Check including the frame-coordinate jump when transferring
between consecutive panels. -/
def joint : Bool :=
  all7 fun i ↦
    cond (stable i)
      ((Bound.lit (l.right (l.matchIndex i)) + l.jump n i).inside (n.left i))
      ((Bound.lit (n.left i) + l.jump n i).inside (l.right i))

end Segment

/-- Check one segment, given the next. -/
def link (c : Cell) (l n : Segment) :=
  l.high c && (l.basic && l.forcing c && l.joint n)

/-- For splitting a link verification to save memory. -/
theorem splitLink {c : Cell} {l n : Segment}
    (h : l.high c) (r : l.basic && l.forcing c && l.joint n) : link c l n :=
  Bool.and_eq_true_iff.mpr ⟨h, r⟩

/-! ### Bridge

For a given end let X₀ and P₀ be the first panel's left-end
approximation and frame. Initial values are as in
`End.initial`: x + jump (outgoing) or reflect x (incoming), with
x the seam state. `toPanel` means `P₀ (initial - X₀)`, thus
affine in x, with linear part S given by P₀ with some columns
negated in the incoming case.

The seven residuals are five seam equations and the two conditions
`toPanel[0] - v`, with `v` (on each side) supplied as external
forcing. The Collar update is a preconditioned step for these seven,
on errors from the seam state approximation X.

To estimate: find a secant matrix A of the residual map, `res`,
between X and X+e. Then with `M = I - BA`,

* the update `e' = e - B res(X+e) = M e - B res(X)`;
* for the stable lanes at panel start, use
  `toPanel(X+e') = toPanel(X) + S M e - (S B) res(X)`.

We check bounds on these. We compute M and SB with polynomials;
entrywise upper bounds on norms suffice for final matrix-vector
products.
-/

def allEnd (f : End → Bool) := f .outgoing && f .incoming

def all3 (f : Fin 3 → Bool) := f 0 && f 1 && f 2

def all5 (f : Fin 5 → Bool) := f 0 && f 1 && f 2 && f 3 && f 4

/-- Linear part of `End.initial`. -/
def orient [Neg α] (w : End) (x : State α) : State α :=
  fun i ↦ if w = .incoming ∧ (i = 1 ∨ i = 2 ∨ i = 4) then -x i else x i

/-- Inputs for the collar.

`flipped` lets us reuse a chain of segments on the other side,
negating h in its parameterization.
-/
structure Bridge where
  m : ℕ
  y : ℕ
  s : ℕ
  lo : Box
  u : Packed ⟨m, y, 1, 1⟩
  H : Packed ⟨m, y, 1, 1⟩
  du : ℕ
  dH : ℕ
  x : State (Packed ⟨m, y, s, 1⟩)
  hints : Hints ⟨m, y, s, 1⟩
  inv : Mat (Packed lo)
  radius : State ℕ
  flipped : End → Bool
  densityHints : Density.Hints ⟨m, y, 1, s⟩

namespace Bridge

variable (c : Cell) (d : Bridge) (p : End → Segment)

def hi : Box := ⟨d.m, d.y, d.s, 1⟩

def ctrlU : Poly d.hi :=
  (massPart d.u).resize d.hi + Poly.lit d.du * .varS

def ctrlH : Poly d.hi :=
  (massPart d.H).resize d.hi + Poly.lit d.dH * Poly.varH.pad 1

def X : State (Poly d.hi) := fun i ↦ source (d.x i)

def tube : State (Poly d.hi) := fun i ↦ (d.X i).pad (d.radius i)

def B : Mat (Poly d.lo) := fun i j ↦ source (d.inv i j)

/-- B,J,G on the whole collar enclosure. Used also for the density test. -/
def data : Fin 3 → Poly d.hi :=
  letI := Poly.ops (b := d.hi) d.hints
  seamData (c.q d.hi) d.tube

def velocities : State (Poly d.hi) :=
  letI := Poly.ops (b := d.hi) d.hints
  rhs (c.q d.hi) d.tube

/-- First five residuals at X. -/
def seamX : Fin 5 → Poly d.hi :=
  letI := Poly.ops (b := d.hi) d.hints
  seam (c.q d.hi) d.ctrlU d.ctrlH d.X

def linearize : Fin 5 → AD Index d.lo :=
  letI := secantOps d.lo d.hints
  seam (fun i ↦ .const (c.q d.lo i))
    (.const (d.ctrlU.resize d.lo))
    (.const (d.ctrlH.resize d.lo))
    (fun i ↦ .seed ((d.tube i).resize d.lo) i)

def adjust (w) (f : Poly b) := cond (d.flipped w) f.flipH f

/-- Initial at X (padding allows the jump). -/
def start (w : End) : State (Poly d.hi) :=
  fun i ↦ (orient w d.X i).pad 1

/-- Left-end data of the first panels. -/
def X₀ (w : End) : State (Poly d.hi) :=
  c.eqm d.hi + fun i ↦ (d.adjust w ((p w).edgeDelta false i)).resize d.hi

def P₀ (w : End) : Mat (Poly d.lo) :=
  fun i j ↦ (d.adjust w ((p w).edgeP false i j)).resize d.lo

def S (w : End) : Mat (Poly d.lo) :=
  fun i ↦ orient w (d.P₀ p w i)

/-- Bound for toPanel(X). -/
def drift (w : End) : State Bound :=
  mv (entries (d.P₀ p w)) (fun i ↦ cap (d.start w i - d.X₀ c p w i))

/-- Bound for residuals at X. -/
def src : State Bound :=
  Collar.pack (fun i ↦ cap (d.seamX c i))
    (fun w ↦ d.drift c p w 0 + .lit ((p w).left 0))

def A : Mat (Poly d.lo) :=
  Collar.pack (fun i ↦ (d.linearize c i).d) (fun w ↦ d.S p w 0)

/-- Bound for M e. -/
def rem : State Bound :=
  mv (entries (idSub (mm d.B (d.A c p)))) (lits d.radius)

/-- Bounds for toPanel(X+e') at one end. -/
def stableTest (w : End) : Bool :=
  let limits :=
    d.drift c p w +
    mv (entries (d.S p w)) (d.rem c p) +
    mv (entries (mm (d.S p w) d.B)) (d.src c p)
  all7 fun i ↦ cond (stable i) ((limits i).inside ((p w).left i)) true

def setup : Bool :=
  d.hi.ok && d.lo.ok && Nat.ble 1 d.du && Nat.ble 1 d.dH &&
    all7 fun i ↦ Nat.ble 1 (d.radius i)

def tubeTest : Bool :=
  (all7 fun i ↦ (d.velocities c i).ok) && (d.velocities c 1).pos &&
    (all3 fun i ↦ (d.data c i).ok) && (d.data c 1).pos

def collarTest : Bool :=
  (all5 fun i ↦ (d.linearize c i).val.ok) &&
    inside (d.rem c p) d.radius &&
    inside (d.rem c p + mv (entries d.B) (d.src c p)) d.radius &&
    allEnd (d.stableTest c p)

def test : Bool :=
  d.setup && d.tubeTest c && d.collarTest c p &&
    Density.check d.du d.dH (d.data c) d.densityHints

end Bridge

/-! ### Certificate structure -/

def pair (fwd back : Segment) : End → Segment
  | .outgoing => fwd
  | .incoming => back

/-- Chain starting with the given segment and eventually repeating a tail. -/
inductive Chain (c : Cell) : Segment → Prop
  | tail (l) (last : l.tail) (test : link c l l) : Chain c l
  | cons (l n) (test : link c l n) (more : Chain c n) : Chain c l

/-- Successful verification between two edges. -/
inductive Certified : Edge → Edge → Prop
  | tile (c : Cell) (fwd back : Segment) (bridge : Bridge)
      (hf : Chain c fwd) (hb : Chain c back)
      (test : bridge.test c (pair fwd back)) : Certified c.lower c.upper
  | join {a b c} : Certified a b → Certified b c → Certified a c

end OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Checker
