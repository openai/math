module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Plane.Source

/-!
# Normalized Rosen algebra

See the overview in `Plane.Source`.

* Slot algebra: three formal parameters, squares zero. Grouped by
  degree: root, leaf, pair, tip (the cubic). Pair indexed by
  **missing** leaf, arithmetic on indices mod 3.
* `Unroll` gives exactly the Einstein tensor with sums unrolled,
  around Minkowski, no cosmological term. `inverse` uses finite
  geometric series, which will suffice in the Slot algebra.
* A `Patch` gives the metric jet for each proper slot,
  with zero tip. Its Einstein tensor is `Patch.response`
  (`h` to be 1/2). `Ink.board` gives an explicit family of
  patches: these are our candidate solutions to the constraints,
  whose response at cubic order will yield our kernel formula.
* The calculations are shallow: just add, multiply, etc., even
  on formal objects. We prove the formulas commute with maps
  preserving these operations (`Mor`).
* `Mill`: small kernel-reducible Horner polynomial evaluator
  with dyadic quadratic-field coefficients. `Mill.read` interprets
  its output. Thus we can check identities by reflection.
* Main outputs:
  * `Mill.Linear.laws`: triangular form of UU to determine the
    screen trace, UY for vY, YY for transverse velocity and vv,
    in the linearized constraint on a harmonic. The tests only
    compute what we need after earlier fields match.
    `Null.trace_zero`, `Null.rigid` for the homogeneous problem.
  * `difference`: for two patches agreeing to lower order,
    the difference at the next order solves the linearized constraint
    provided both solve that constraint at that slot.
  * `board_solution`: exact check of the constraints for our ansatz,
    and of its cubic screen response. This calculation captures also
    the flat leading term for the rank result.

This implements the algebra in black-hole manuscript; we have set up here to *exactly* solve the
proper slots (up to simple integrations), rather than bounding the
form of the transfer equations. Later files will normalize actual jets
and relate the Einstein calculation to the formulas here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Plane.Score

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Matrix

/-! ## Square-free three-variable algebra -/

structure Slot (R : Type) where
  root : R
  leaf : Fin 3 → R
  pair : Fin 3 → R
  tip : R

variable {R : Type}

namespace Slot

def base [Zero R] (x : R) : Slot R :=
  ⟨x, fun _ => 0, fun _ => 0, 0⟩

instance [Zero R] : Zero (Slot R) := ⟨base 0⟩
instance [Zero R] [One R] : One (Slot R) := ⟨base 1⟩

instance [Add R] : Add (Slot R) :=
  ⟨fun x y => ⟨x.root + y.root, fun i => x.leaf i + y.leaf i, fun i => x.pair i + y.pair i, x.tip + y.tip⟩⟩
instance [Sub R] : Sub (Slot R) :=
  ⟨fun x y => ⟨x.root - y.root, fun i => x.leaf i - y.leaf i, fun i => x.pair i - y.pair i, x.tip - y.tip⟩⟩
instance [Neg R] : Neg (Slot R) :=
  ⟨fun x => ⟨-x.root, fun i => -x.leaf i, fun i => -x.pair i, -x.tip⟩⟩

def otherTwo (f : Fin 3 → Fin 3 → R) (i : Fin 3) : R :=
  if i = 0 then f 1 2 else if i = 1 then f 2 0 else f 0 1

instance [Mul R] [Add R] : Mul (Slot R) :=
  ⟨fun x y =>
    ⟨x.root * y.root,
     fun i => x.root * y.leaf i + x.leaf i * y.root,
     fun i => x.root * y.pair i + x.pair i * y.root +
      otherTwo (fun j k => x.leaf j * y.leaf k + x.leaf k * y.leaf j) i,
     x.root * y.tip + x.tip * y.root + sum3 fun i => x.leaf i * y.pair i + x.pair i * y.leaf i⟩⟩

@[ext] lemma ext {x y : Slot R}
    (r : x.root = y.root) (l : ∀ i, x.leaf i = y.leaf i)
    (p : ∀ i, x.pair i = y.pair i) (t : x.tip = y.tip) : x = y :=
  by cases x; cases y; cases r; cases funext l; cases funext p; cases t; rfl

@[simp] lemma root_base [Zero R] (r : R) : (base r).root = r := rfl
@[simp] lemma leaf_base [Zero R] (r : R) (i) : (base r).leaf i = 0 := rfl
@[simp] lemma pair_base [Zero R] (r : R) (i) : (base r).pair i = 0 := rfl
@[simp] lemma tip_base [Zero R] (r : R) : (base r).tip = 0 := rfl

@[simp] lemma root_zero [Zero R] : (0 : Slot R).root = 0 := rfl
@[simp] lemma leaf_zero [Zero R] (i) : (0 : Slot R).leaf i = 0 := rfl
@[simp] lemma pair_zero [Zero R] (i) : (0 : Slot R).pair i = 0 := rfl
@[simp] lemma tip_zero [Zero R] : (0 : Slot R).tip = 0 := rfl

@[simp] lemma root_one [Zero R] [One R] : (1 : Slot R).root = 1 := rfl
@[simp] lemma leaf_one [Zero R] [One R] (i) : (1 : Slot R).leaf i = 0 := rfl
@[simp] lemma pair_one [Zero R] [One R] (i) : (1 : Slot R).pair i = 0 := rfl
@[simp] lemma tip_one [Zero R] [One R] : (1 : Slot R).tip = 0 := rfl

@[simp] lemma root_add [Add R] (x y : Slot R) : (x + y).root = x.root + y.root := rfl
@[simp] lemma leaf_add [Add R] (x y : Slot R) (i) : (x + y).leaf i = x.leaf i + y.leaf i := rfl
@[simp] lemma pair_add [Add R] (x y : Slot R) (i) : (x + y).pair i = x.pair i + y.pair i := rfl
@[simp] lemma tip_add [Add R] (x y : Slot R) : (x + y).tip = x.tip + y.tip := rfl

@[simp] lemma root_neg [Neg R] (x : Slot R) : (-x).root = -x.root := rfl
@[simp] lemma leaf_neg [Neg R] (x : Slot R) (i) : (-x).leaf i = -x.leaf i := rfl
@[simp] lemma pair_neg [Neg R] (x : Slot R) (i) : (-x).pair i = -x.pair i := rfl
@[simp] lemma tip_neg [Neg R] (x : Slot R) : (-x).tip = -x.tip := rfl

@[simp] lemma root_sub [Sub R] (x y : Slot R) : (x - y).root = x.root - y.root := rfl
@[simp] lemma leaf_sub [Sub R] (x y : Slot R) (i) : (x - y).leaf i = x.leaf i - y.leaf i := rfl
@[simp] lemma pair_sub [Sub R] (x y : Slot R) (i) : (x - y).pair i = x.pair i - y.pair i := rfl
@[simp] lemma tip_sub [Sub R] (x y : Slot R) : (x - y).tip = x.tip - y.tip := rfl

variable [Mul R] [Add R] (x y : Slot R)
lemma root_mul : (x * y).root = x.root * y.root := rfl
lemma leaf_mul (i) : (x * y).leaf i = x.root * y.leaf i + x.leaf i * y.root := rfl
lemma pair_mul (i) : (x * y).pair i =
    x.root * y.pair i + x.pair i * y.root +
      (x.leaf (i + 1) * y.leaf (i + 2) + x.leaf (i + 2) * y.leaf (i + 1)) := by
  fin_cases i <;> rfl
lemma tip_mul : (x * y).tip = x.root * y.tip + x.tip * y.root +
    sum3 fun i => x.leaf i * y.pair i + x.pair i * y.leaf i := rfl
end Slot

instance [Zero R] [NatCast R] : NatCast (Slot R) := ⟨fun n => .base n⟩

/-! ## Jet-level Einstein formula -/

structure RJet (R : Type) where
  g : Sq 4 R
  d : Fin 4 → Sq 4 R
  dd : Fin 4 → Fin 4 → Sq 4 R

namespace Unroll

def mink [Zero R] [One R] [Neg R] : Sq 4 R :=
  !![0, -1, 0, 0; -1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

def sum4 [Add R] (f : Fin 4 → R) : R :=
  (f 0 + f 1) + (f 2 + f 3)

variable [Zero R] [One R] [Add R] [Sub R] [Neg R] [Mul R] [NatCast R]

def mm (A B : Sq 4 R) : Sq 4 R :=
  Matrix.of fun i j => sum4 fun k => A i k * B k j

def inverse (g : Sq 4 R) : Sq 4 R :=
  let d := mm mink (g - mink)
  mink - mm d (mink - mm d (mink - mm d mink))

variable (h : R)

def gamma (u : Sq 4 R) (d : Fin 4 → Sq 4 R) (i j k : Fin 4) : R :=
  h * sum4 (fun a => u i a * (d j k a + d k j a - d a j k))

def ricci (g : RJet R) (u : Sq 4 R) : Sq 4 R :=
  let G := gamma h u g.d
  let dG i j k l := gamma h u (g.dd i) j k l +
    gamma h (-(mm (mm u (g.d i)) u)) g.d j k l
  Matrix.of fun j l => sum4 fun i =>
    dG i i l j - dG l i i j +
      sum4 fun a => G i i a * G a l j - G i l a * G a i j

def ein (g : RJet R) : Sq 4 R :=
  let u := inverse g.g
  let r := ricci h g u
  let tr := h * sum4 (fun i => sum4 fun j => u i j * r i j)
  Matrix.of fun i j => r i j - tr * g.g i j

end Unroll

/-! ## Harmonic jets -/

/-!
Normalized coordinates: U, v, and two screen coordinates Y.
For each proper slot give a single harmonic in (U,Y).
We use gauge with sparse U slots, and symmetry in the mixed
blocks. Thus the nontrivial fields are:

* vv and vY components (`Mixed`);
* YY components;
* for jets also one and two v derivatives.

`Face` collects just what controls our constraints (UU, UY and
YY equations) in each proper nonempty slot, and controls the YY
answer at cubic order. `Tail` collects the rest of that slot.
Background (`Ground`): Minkowski value; v-derivatives of screen
(`step`) and of Uv component (`uv`).

We allow arbitrary v-v second derivatives except UU component is set
to zero (ignoring that part of `acc`).
-/

structure Mixed (R : Type) where
  vv : R
  vy : Vec R

structure Face (R : Type) where
  mixed : Mixed R
  yy : Sq 2 R
  vel : Sq 2 R

structure Tail (R : Type) where
  vel : Mixed R
  acc : Sq 4 R

structure Ground (R : Type) where
  step : Sq 2 R
  uv : R
  acc : Sq 4 R

section
variable [Zero R] [One R] [Add R] [Sub R] [Neg R] [Mul R] [NatCast R]

def block (uv : R) (m : Mixed R) (h : Sq 2 R) : Sq 4 R :=
  !![0, uv, 0, 0;
     uv, m.vv, m.vy.1, m.vy.2;
     0, m.vy.1, h 0 0, h 0 1;
     0, m.vy.2, h 1 0, h 1 1]

/-- Harmonic jet at a point: derivative symbols (r; t,0). -/
def mode (r t : R) (g v acc : Sq 4 R) : RJet R :=
  let p := ![r, 0, t, 0]
  let d i := Matrix.of fun k l => if i = 1 then v k l else p i * g k l
  ⟨g, d, fun i j => Matrix.of fun k l =>
    if i ≠ 1 then p i * d j k l
    else if j ≠ 1 then p j * v k l
    else if k = 0 ∧ l = 0 then 0 else acc k l⟩

def Ground.jet (b : Ground R) : RJet R :=
  mode 0 0 Unroll.mink (block b.uv ⟨0, 0⟩ b.step) b.acc

def Face.jet (r t : R) (f : Face R) (g : Tail R) : RJet R :=
  mode r t (block 0 f.mixed f.yy) (block 0 g.vel f.vel) g.acc

structure Patch (R : Type) where
  root : RJet R
  leaf : Fin 3 → RJet R
  pair : Fin 3 → RJet R

namespace Patch
variable (p : Patch R)

def get (f : RJet R → R) : Slot R :=
  ⟨f p.root, fun i => f (p.leaf i), fun i => f (p.pair i), 0⟩

def bundle : RJet (Slot R) :=
  ⟨Matrix.of fun i j => p.get fun g => g.g i j,
    fun i => Matrix.of fun j k => p.get fun g => g.d i j k,
    fun i j => Matrix.of fun k l => p.get fun g => g.dd i j k l⟩

def response (h : R) : Sq 4 (Slot R) :=
  Unroll.ein (.base h) p.bundle

end Patch
end

section
variable [Zero R] [One R] [Add R] [Sub R] [Neg R] [Mul R] [NatCast R]
namespace Ink
variable (k : Ink R) (e : Scale R) (t : R)

/-! Candidate. The velocities in these formulas are what one gets
using the transport equations on u,q (see `Plane.Source`). The
point is that, working with normalized jets, we can verify the
constraints on this ansatz, then use linear uniqueness to infer
that an actual solution has these velocities (and satisfies the
transport equations). -/

def homogeneous (ρ v : R) (u : Vec R) : Mixed R :=
  ⟨ρ * ((e.c - e.a) * u.1 - 2 * e.b * u.2) + v * v * u.1, sc v u⟩

def leaf (i : Fin 3) (u : Vec R) : Face R :=
  ⟨homogeneous e (k.ri i) (k.ri i * side t i) u, hat u,
   e.vel (hat u) (hat (k.spin e u)) (e.l + k.phase t i)⟩

/-- Certificates for the non-screen components in each pair word.
Polynomial witnesses (from solving UY and the screen trace equation). -/
def mixed (i : Fin 3) (x y q : Vec R) : Mixed R :=
  let p := homogeneous e (-k.ri i) (k.ri i * side t i) q
  let A := x.1 * y.1
  let B := x.2 * y.2
  let X := x.1 * y.2
  let Y := x.2 * y.1
  let z := t * t
  let s := k.s
  let row (aa ac az ba bc bz vx vy ea eb ex ey : R) : Mixed R :=
    ⟨p.vv + k.h * k.h * ((aa * e.a + ac * e.c + az * z) * A + (ba * e.a + bc * e.c + bz * z) * B +
        (vx * X + vy * Y) * e.b),
     p.vy + sc (k.h * k.h * t) (ea * A + eb * B, ex * X + ey * Y)⟩
  ![row (10 - 2 * s) (-30 - 6 * s) (6 - 3 * s) 6 (-26 - 8 * s) (2 - s) (8 + 20 * s) (-24 * s)
      (4 - 8 * s) (-6 * s) (-4) (8 - 2 * s),
    row (8 - s) (-12 - 3 * s) (-3 + 3 * s) (3 * s) (-4 - 7 * s) (1 - s) (-12 * s) (16 + 4 * s)
      (-2 + 4 * s) 6 (-8 + 2 * s) (2 * s),
    row (10 - 4 * s) (-94 + 64 * s) (24 - 19 * s) (6 - 6 * s) (-90 + 66 * s) (24 - 19 * s)
      (64 - 40 * s) (-56 + 44 * s) (32 - 22 * s) (32 - 22 * s) (12 - 6 * s) (-12 + 6 * s)] i

def pair (i : Fin 3) (x y q : Vec R) : Face R :=
  let B := k.pedestal i x y + hat q
  let v := k.pedestal i (k.spin e x) y + k.pedestal i x (k.spin e y) +
    hat (k.rhs e t i x y q)
  ⟨k.mixed e t i x y q, B, e.vel B v (k.drift t - k.phase t i)⟩

def board (u q : Fin 3 → Vec R) (uv : R) (acc : Sq 4 R) (w n : Fin 3 → Tail R) : Patch R :=
  ⟨Ground.jet ⟨e.step, uv, acc⟩,
    fun i => (k.leaf e t i (u i)).jet (k.r i) (side t i) (w i),
    fun i => (k.pair e t i (u (i + 1)) (u (i + 2)) (q i)).jet (-k.r i) (-side t i) (n i)⟩

end Ink
end

/-- k contains the expected constants. -/
structure Ink.Ok {R : Type} [Field R] (k : Ink R) : Prop where
  half : k.h = 2⁻¹
  sq : k.s ^ 2 = 2

/-! ## Output components -/

instance [Zero R] : Zero (Mixed R) := ⟨⟨0, 0⟩⟩
instance [Zero R] : Zero (Tail R) := ⟨⟨0, 0⟩⟩

/-- Select a leaf or pair. -/
inductive Row
  | leaf (i : Fin 3)
  | pair (i : Fin 3)

def Row.pick : Row → (Fin 3 → R) → (Fin 3 → R) → R
  | .leaf i, x, _ => x i
  | .pair i, _, y => y i

def Slot.row (r : Row) (p : Slot R) := r.pick p.leaf p.pair
def Patch.row (r : Row) (p : Patch R) := r.pick p.leaf p.pair

def rows (r : Row) (b : Sq 4 (Slot R)) : Sq 4 R := b.map (Slot.row r)
def cubic (b : Sq 4 (Slot R)) : Sq 4 R := b.map Slot.tip

/-- The U-screen entries of a block. -/
def uy (b : Sq 4 R) : Vec R := (b 0 2, b 0 3)

/-- Constraints we'll use on proper slots of the patch. -/
structure Null [Zero R] (b : Sq 4 R) : Prop where
  uu : b 0 0 = 0
  uy : uy b = 0
  yy : yy b = 0

/-- Linearized single wave: extract first leaf from patch.
(Other slots unused; for convenience repeat the same jet there.) -/
def repeatLeaf (b x : RJet R) : Patch R := ⟨b, fun _ => x, fun _ => x⟩

section
variable [Zero R] [One R] [Add R] [Sub R] [Neg R] [Mul R]

def single (h : R) (b x : RJet R) := rows (.leaf 0) ((repeatLeaf b x).response h)

def waveLinear (h : R) (b : Ground R) (r t : R) (x : Face R) :=
  single h b.jet (x.jet r t 0)

end

/-! ## Naturality of the formulas -/

/-- Preserves just arithmetic operations. -/
structure Mor (R S : Type)
    [Zero R] [One R] [Add R] [Sub R] [Neg R] [Mul R] [NatCast R]
    [Zero S] [One S] [Add S] [Sub S] [Neg S] [Mul S] [NatCast S] where
  fn : R → S
  zero : fn 0 = 0
  one : fn 1 = 1
  add (x y) : fn (x + y) = fn x + fn y
  sub (x y) : fn (x - y) = fn x - fn y
  neg (x) : fn (-x) = -fn x
  mul (x y) : fn (x * y) = fn x * fn y
  natCast (x : ℕ) : fn x = x

namespace Mor

variable {S : Type}
variable [Zero R] [One R] [Add R] [Sub R] [Neg R] [Mul R] [NatCast R]
variable [Zero S] [One S] [Add S] [Sub S] [Neg S] [Mul S] [NatCast S]
variable (f : Mor R S)

def slot : Mor (Slot R) (Slot S) where
  fn p := ⟨f.fn p.root, fun i => f.fn (p.leaf i), fun i => f.fn (p.pair i), f.fn p.tip⟩
  zero := by ext <;> simp [f.zero]
  one := by ext <;> simp [f.one, f.zero]
  add _ _ := by ext <;> simp [f.add]
  neg _ := by ext <;> simp [f.neg]
  sub _ _ := by ext <;> simp [f.sub]
  mul _ _ := by
    ext <;> simp [Slot.root_mul, Slot.leaf_mul, Slot.pair_mul, Slot.tip_mul, sum3, f.add, f.mul]
  natCast n := by
    change Slot.mk (f.fn n) (fun _ => f.fn 0) (fun _ => f.fn 0) (f.fn 0) = _
    rw [f.zero, f.natCast]; rfl

lemma slot_base (x) : f.slot.fn (Slot.base x) = Slot.base (f.fn x) := by
  ext <;> simp [slot, f.zero]

@[local simp] lemma ofNat (n : ℕ) [n.AtLeastTwo] :
    f.fn ofNat(n) = ofNat(n) :=
  f.natCast n

attribute [local simp] zero one add sub neg mul

def vec (x : Vec R) : Vec S := (f.fn x.1, f.fn x.2)
def mat {n : ℕ} (B : Sq n R) : Sq n S := B.map f.fn
def jet (g : RJet R) : RJet S := ⟨f.mat g.g, fun i => f.mat (g.d i), fun i j => f.mat (g.dd i j)⟩
def patch (p : Patch R) : Patch S :=
  ⟨f.jet p.root, fun i => f.jet (p.leaf i), fun i => f.jet (p.pair i)⟩
def mixed (m : Mixed R) : Mixed S := ⟨f.fn m.vv, f.vec m.vy⟩
def tail (t : Tail R) : Tail S := ⟨f.mixed t.vel, f.mat t.acc⟩
def face (x : Face R) : Face S := ⟨f.mixed x.mixed, f.mat x.yy, f.mat x.vel⟩
def ground (b : Ground R) : Ground S := ⟨f.mat b.step, f.fn b.uv, f.mat b.acc⟩
def scale (e : Scale R) : Scale S := ⟨f.fn e.a, f.fn e.b, f.fn e.c, f.fn e.l⟩
def ink (k : Ink R) : Ink S := ⟨f.fn k.h, f.fn k.s⟩

section
variable (x y : Vec R)

lemma vec_zero : f.vec (0 : Vec R) = 0 := by ext <;> simp [vec]
lemma vec_add : f.vec (x + y) = f.vec x + f.vec y := by ext <;> simp [vec]
lemma vec_sub : f.vec (x - y) = f.vec x - f.vec y := by ext <;> simp [vec]
lemma vec_neg : f.vec (-x) = -f.vec x := by ext <;> simp [vec]
end

section
variable {n : ℕ}
variable (x y : Sq n R)

lemma mat_zero : f.mat (0 : Sq n R) = 0 := by ext; simp [mat]
lemma mat_add : f.mat (x + y) = f.mat x + f.mat y := by ext; simp [mat]
lemma mat_sub : f.mat (x - y) = f.mat x - f.mat y := by ext; simp [mat]
lemma mat_neg : f.mat (-x) = -f.mat x := by ext; simp [mat]
end

attribute [local simp] vec_zero vec_add vec_sub vec_neg mat_zero mat_add mat_sub mat_neg
@[local simp] lemma make_vec (x y) : f.vec (x, y) = (f.fn x, f.fn y) := rfl
@[local simp] lemma fst (x : Vec R) : f.fn x.1 = (f.vec x).1 := rfl
@[local simp] lemma snd (x : Vec R) : f.fn x.2 = (f.vec x).2 := rfl

@[local simp] lemma mat_of {n} (b : Fin n → Fin n → R) :
    f.mat (Matrix.of b) = Matrix.of fun i j => f.fn (b i j) := rfl
@[local simp] lemma mat_transpose {n} (b : Sq n R) : f.mat bᵀ = (f.mat b)ᵀ := rfl

@[local simp] lemma make_jet (g d dd) :
    f.jet ⟨g, d, dd⟩ = ⟨f.mat g, fun i => f.mat (d i), fun i j => f.mat (dd i j)⟩ := rfl

@[local simp] lemma make_patch (b u v) :
    f.patch ⟨b, u, v⟩ = ⟨f.jet b, fun i => f.jet (u i), fun i => f.jet (v i)⟩ := rfl
@[local simp] lemma make_mixed (a b) : f.mixed ⟨a, b⟩ = ⟨f.fn a, f.vec b⟩ := rfl
@[local simp] lemma make_tail (a b) : f.tail ⟨a, b⟩ = ⟨f.mixed a, f.mat b⟩ := rfl
@[local simp] lemma make_face (a b c) : f.face ⟨a, b, c⟩ = ⟨f.mixed a, f.mat b, f.mat c⟩ := rfl
@[local simp] lemma make_ground (a b c) :
    f.ground ⟨a, b, c⟩ = ⟨f.mat a, f.fn b, f.mat c⟩ := rfl

open Unroll
@[local simp] lemma map_mink : f.mat mink = mink := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat, mink]

@[local simp] lemma map_sum4 (a) : f.fn (sum4 a) = sum4 fun i => f.fn (a i) := by simp [sum4]

@[local simp] lemma map_mm (a b) : f.mat (mm a b) = mm (f.mat a) (f.mat b) := by
  simp [mm]
  rfl

@[local simp] lemma map_inverse (a) : f.mat (inverse a) = inverse (f.mat a) := by simp [inverse]

@[local simp] lemma map_gamma (h u d i j k) :
    f.fn (gamma h u d i j k) =
      gamma (f.fn h) (f.mat u) (fun a => f.mat (d a)) i j k := by
  simp [gamma]; rfl

@[local simp] lemma map_ricci (h g u) :
    f.mat (ricci h g u) = ricci (f.fn h) (f.jet g) (f.mat u) := by
  simp [ricci]; rfl

lemma map_at {n} (b : Sq n R) (i j) : f.fn (b i j) = f.mat b i j := rfl

lemma map_ein (h g) : f.mat (ein h g) = ein (f.fn h) (f.jet g) := by
  simp [ein, f.map_at]
  rfl

lemma map_bundle (p) : f.slot.jet (Patch.bundle p) = (f.patch p).bundle := by
  simp [Patch.bundle, Patch.get, slot]; rfl

lemma map_response (p h) :
    f.slot.mat (Patch.response p h) = (f.patch p).response (f.fn h) := by
  simp [Patch.response, map_ein, map_bundle, slot_base]

@[local simp] lemma map_block (uv m b) :
    f.mat (block uv m b) = block (f.fn uv) (f.mixed m) (f.mat b) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [block, mat, mixed]

@[local simp] lemma map_list4 (a b c d) (i) :
    f.fn (![a, b, c, d] i) = ![f.fn a, f.fn b, f.fn c, f.fn d] i := by
  fin_cases i <;> rfl

@[local simp] lemma map_mode (r t g v acc) :
    f.jet (mode r t g v acc) = mode (f.fn r) (f.fn t) (f.mat g) (f.mat v) (f.mat acc) := by
  simp [mode, apply_ite f.fn]
  rfl

@[local simp] lemma map_ground (b) : f.jet (Ground.jet b) = (f.ground b).jet := by
  simp [Ground.jet, ground]

@[local simp] lemma map_jet (a b x y) :
    f.jet (Face.jet a b x y) = (f.face x).jet (f.fn a) (f.fn b) (f.tail y) := by
  simp [Face.jet, face, tail]

@[local simp] lemma map_list3 (a b c i) :
    f.fn (![a, b, c] i) = ![f.fn a, f.fn b, f.fn c] i := by
  fin_cases i <;> rfl

@[local simp] lemma map_list3_mixed (a b c i) :
    f.mixed (![a, b, c] i) = ![f.mixed a, f.mixed b, f.mixed c] i := by
  fin_cases i <;> rfl

@[local simp] lemma map_h (k) : f.fn (Ink.h k) = (f.ink k).h := rfl
@[local simp] lemma map_s (k) : f.fn (Ink.s k) = (f.ink k).s := rfl
@[local simp] lemma map_a (e) : f.fn (Scale.a e) = (f.scale e).a := rfl
@[local simp] lemma map_b (e) : f.fn (Scale.b e) = (f.scale e).b := rfl
@[local simp] lemma map_c (e) : f.fn (Scale.c e) = (f.scale e).c := rfl
@[local simp] lemma map_l (e) : f.fn (Scale.l e) = (f.scale e).l := rfl

@[local simp] lemma map_vv (m) : f.fn (Mixed.vv m) = (f.mixed m).vv := rfl
@[local simp] lemma map_vy (m) : f.vec (Mixed.vy m) = (f.mixed m).vy := rfl

@[local simp] lemma map_dot (x y) :
    f.fn (dot x y) = dot (f.vec x) (f.vec y) := by
  simp [dot]

@[local simp] lemma map_sc (a x) :
    f.vec (sc a x) = sc (f.fn a) (f.vec x) := by
  simp [sc]

@[local simp] lemma map_J (x) :
    f.vec (J x) = J (f.vec x) := by
  simp [J]

@[local simp] lemma map_form (a b c) :
    f.mat (form a b c) = form (f.fn a) (f.fn b) (f.fn c) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

@[local simp] lemma map_hat (x) :
    f.mat (hat x) = hat (f.vec x) := by
  simp [hat]

@[local simp] lemma map_unit (a) :
    f.mat (unit a) = unit (f.fn a) := by
  simp [unit]

@[local simp] lemma map_flat (a A) :
    f.mat (flat a A) = flat (f.fn a) (f.mat A) := by
  simp [flat]; rfl

@[local simp] lemma map_r (k i) :
    f.fn (Ink.r k i) = Ink.r (f.ink k) i := by
  simp [Ink.r]

@[local simp] lemma map_ri (k i) :
    f.fn (Ink.ri k i) = Ink.ri (f.ink k) i := by
  simp [Ink.ri]

@[local simp] lemma map_alpha (k i) :
    f.fn (Ink.alpha k i) = Ink.alpha (f.ink k) i := by
  simp [Ink.alpha]

@[local simp] lemma map_trace (k i) :
    f.fn (Ink.trace k i) = Ink.trace (f.ink k) i := by
  simp [Ink.trace]

@[local simp] lemma map_source (k u) :
    f.vec (Ink.source k u) = Ink.source (f.ink k) (fun j => f.vec (u j)) := by
  simp [Ink.source, sum3]

@[local simp] lemma map_grad (k i z x y) :
    f.vec (Ink.grad k i z x y) = Ink.grad (f.ink k) i (f.vec z) (f.vec x) (f.vec y) := by
  simp [Ink.grad]

@[local simp] lemma map_offset (k i x y) :
    f.vec (Ink.offset k i x y) = Ink.offset (f.ink k) i (f.vec x) (f.vec y) := by
  simp [Ink.offset]

@[local simp] lemma map_pedestal (k i x y) :
    f.mat (Ink.pedestal k i x y) = Ink.pedestal (f.ink k) i (f.vec x) (f.vec y) := by
  simp [Ink.pedestal]

@[local simp] lemma map_M (k u q) :
    f.fn (Ink.M k u q) =
      Ink.M (f.ink k) (fun j => f.vec (u j)) (fun j => f.vec (q j)) := by
  simp [Ink.M]

@[local simp] lemma map_N (k u q) :
    f.fn (Ink.N k u q) =
      Ink.N (f.ink k) (fun j => f.vec (u j)) (fun j => f.vec (q j)) := by
  simp [Ink.N, sum3]

@[local simp] lemma map_step (e) :
    f.mat (Scale.step e) = Scale.step (f.scale e) := by
  simp [Scale.step]

@[local simp] lemma map_spinMat (e) :
    f.mat (Scale.spinMat e) = Scale.spinMat (f.scale e) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat, Scale.spinMat]

@[local simp] lemma map_shear (e) :
    f.mat (Scale.shear e) = Scale.shear (f.scale e) := by
  simp [Scale.shear]

@[local simp] lemma map_aim (e) :
    f.vec (Scale.aim e) = Scale.aim (f.scale e) := by
  simp [Scale.aim]

@[local simp] lemma map_mul2 (A B) :
    f.mat (mul2 A B) = mul2 (f.mat A) (f.mat B) := by
  simp [mul2]; rfl

@[local simp] lemma map_vel (e A B t) :
    f.mat (Scale.vel e A B t) = Scale.vel (f.scale e) (f.mat A) (f.mat B) (f.fn t) := by
  simp [Scale.vel]

@[local simp] lemma map_side (t i) :
    f.fn (side t i) = side (f.fn t) i := by
  simp [side]

@[local simp] lemma map_mu (k e) :
    f.fn (Ink.mu k e) = Ink.mu (f.ink k) (f.scale e) := by
  simp [Ink.mu]

@[local simp] lemma map_spin (k e x) :
    f.vec (Ink.spin k e x) = Ink.spin (f.ink k) (f.scale e) (f.vec x) := by
  simp [Ink.spin]

@[local simp] lemma map_slow (k e z) :
    f.mat (Ink.slow k e z) = Ink.slow (f.ink k) (f.scale e) (f.vec z) := by
  simp [Ink.slow]

@[local simp] lemma map_fast (k z) :
    f.mat (Ink.fast k z) = Ink.fast (f.ink k) (f.vec z) := by
  simp [Ink.fast]

@[local simp] lemma map_phase (k t i) :
    f.fn (Ink.phase k t i) = Ink.phase (f.ink k) (f.fn t) i := by
  simp [Ink.phase]

@[local simp] lemma map_drift (k t) :
    f.fn (Ink.drift k t) = Ink.drift (f.ink k) (f.fn t) := by
  simp [Ink.drift]

@[local simp] lemma map_rhs (k e t i x y z) :
    f.vec (Ink.rhs k e t i x y z) =
      Ink.rhs (f.ink k) (f.scale e) (f.fn t) i (f.vec x) (f.vec y) (f.vec z) := by
  simp [Ink.rhs]

@[local simp] lemma map_force (k e t u q) :
    f.mat (Ink.force k e t u q) =
      Ink.force (f.ink k) (f.scale e) (f.fn t) (fun j => f.vec (u j))
        (fun j => f.vec (q j)) := by
  simp [Ink.force]

@[local simp] lemma map_homogeneous (e a b x) :
    f.mixed (Ink.homogeneous e a b x) =
      Ink.homogeneous (f.scale e) (f.fn a) (f.fn b) (f.vec x) := by
  simp [Ink.homogeneous]

@[local simp] lemma map_leaf (k e t i x) :
    f.face (Ink.leaf k e t i x) =
      Ink.leaf (f.ink k) (f.scale e) (f.fn t) i (f.vec x) := by
  simp [Ink.leaf]

@[local simp] lemma map_mixed (k e t i x y z) :
    f.mixed (Ink.mixed k e t i x y z) =
      Ink.mixed (f.ink k) (f.scale e) (f.fn t) i (f.vec x) (f.vec y) (f.vec z) := by
  simp [Ink.mixed]

@[local simp] lemma map_pair (k e t i x y z) :
    f.face (Ink.pair k e t i x y z) =
      Ink.pair (f.ink k) (f.scale e) (f.fn t) i (f.vec x) (f.vec y) (f.vec z) := by
  simp [Ink.pair]

@[local simp] lemma map_board (k e t u q a A w n) :
    f.patch (Ink.board k e t u q a A w n) =
      Ink.board (f.ink k) (f.scale e) (f.fn t) (fun j => f.vec (u j))
        (fun j => f.vec (q j)) (f.fn a) (f.mat A) (fun j => f.tail (w j))
        (fun j => f.tail (n j)) := by
  simp [Ink.board]

lemma map_tail_zero : f.tail 0 = 0 := by
  change Tail.mk ⟨f.fn 0, f.vec 0⟩ (f.mat 0) = _
  rw [f.zero, f.vec_zero, f.mat_zero]; rfl

lemma map_yy (b) : f.mat (yy b) = yy (f.mat b) := rfl
lemma map_uy (b) : f.vec (uy b) = uy (f.mat b) := rfl

lemma map_rows (r b) : f.mat (rows r b) = rows r (f.slot.mat b) := by
  cases r <;> rfl

lemma map_single (h b x) : f.mat (single h b x) = single (f.fn h) (f.jet b) (f.jet x) := by
  rw [single, map_rows, map_response]
  rfl

lemma map_waveLinear (h b r t x) :
    f.mat (waveLinear h b r t x) =
      waveLinear (f.fn h) (f.ground b) (f.fn r) (f.fn t) (f.face x) := by
  rw [waveLinear, map_single, map_ground, map_jet, map_tail_zero]
  rfl
end Mor

/-! ## Polynomial evaluator -/

namespace Mill

/-- Zero; constant (a + b√2) / 2^e; Horner node xᵢ·p+q.
Largest variable outside. -/
inductive P
  | zero
  | c (e : ℕ) (a b : ℤ)
  | x (i : ℕ) (p q : P)

namespace P

/-! Explicit recursors (including strict constructors) for efficiency
of kernel reduction. No invariants needed for soundness. -/

def force (p : P) (k : P → P) : P :=
  P.rec (k zero) (fun e a b => k (c e a b))
    (fun i p q _ _ => k (x i p q)) p

def step (i : ℕ) (p q : P) : P :=
  P.rec q
    (fun e a b => force q (x i (c e a b)))
    (fun j p₁ p₂ _ _ => force q (x i (x j p₁ p₂))) p

def forceN (n : ℕ) (k : ℕ → P) : P :=
  Nat.rec (k .zero) (fun n _ => k n.succ) (n + 0)

def forceI (a : ℤ) (k : ℤ → P) : P :=
  Int.rec (fun n => forceN n fun n => k (.ofNat n))
    (fun n => forceN n fun n => k (.negSucc n)) a

def mk (e : ℕ) (a b : ℤ) : P :=
  forceI a fun a =>
  forceI b fun b =>
  Bool.rec (forceN e fun e => c e a b) zero ((a == 0) && (b == 0))

def neg : P → P :=
  P.rec zero (fun e a b => mk e (-a) (-b)) (fun i _ _ => step i)

def cadd (e : ℕ) (a b : ℤ) (f : ℕ) (r s : ℤ) : P :=
  Bool.rec
    (let d : ℤ := Int.ofNat (2 ^ (e - f))
     mk e (a + r * d) (b + s * d))
    (let d : ℤ := Int.ofNat (2 ^ (f - e))
     mk f (a * d + r) (b * d + s))
    (Nat.ble e f)

def add : P → P → P :=
  P.rec id
    (fun e a b =>
      P.rec (c e a b) (cadd e a b)
        (fun j r _ _ => step j r))
    (fun i p q hp hq =>
      P.rec (x i p q)
        (fun f a b => step i p (hq (c f a b)))
        (fun j r s _ hs =>
          Bool.rec
            (Bool.rec
              (step i p (hq (x j r s)))
              (step j r hs)
              (Nat.ble i j))
            (step i (hp r) (hq s))
            (Nat.beq i j)))

def cmul (e : ℕ) (a b : ℤ) (f : ℕ) (r s : ℤ) : P :=
  mk (e + f) (a * r + 2 * b * s) (a * s + b * r)

def mul : P → P → P :=
  P.rec (fun _ => zero)
    (fun e a b =>
      P.rec zero (cmul e a b)
        (fun j _ _ => step j))
    (fun i _ _ hp hq =>
      P.rec zero
        (fun f a b => step i (hp (c f a b)) (hq (c f a b)))
        (fun j r s hr hs =>
          Bool.rec
            (Bool.rec
              (step i (hp (x j r s)) (hq (x j r s)))
              (step j hr hs)
              (Nat.ble i j))
            (step i (add (hp (x j r s)) (hq r)) (hq s))
            (Nat.beq i j)))

instance : Neg P := ⟨neg⟩
instance : Add P := ⟨add⟩
instance : Sub P := ⟨fun p q => p + -q⟩
instance : Mul P := ⟨mul⟩
instance : Zero P := ⟨.zero⟩
instance : One P := ⟨mk 0 1 0⟩
instance : NatCast P := ⟨fun n => mk 0 n 0⟩

def half := mk 1 1 0
def rt := mk 0 0 1

def var (i : ℕ) : P :=
  forceN i fun i => step i 1 0

def ok : P → Bool :=
  P.rec true (fun _ _ _ => false) (fun _ _ _ _ _ => false)

end P

end Mill

/-! ## Soundness of the polynomial evaluator -/

namespace Mill.P

variable {R : Type} [Field R] (s : R) (v : ℕ → R)

def eval : P → R
  | zero => 0
  | c e a b => (a + b * s) / 2 ^ e
  | x i p q => v i * eval p + eval q

@[local simp] private lemma force_eq (p : P) (k) : force p k = k p := by cases p <;> rfl
@[local simp] private lemma forceN_eq (n : ℕ) (k) : forceN n k = k n := by cases n <;> rfl
@[local simp] private lemma forceI_eq (a : ℤ) (k) : forceI a k = k a := by
  cases a
  · change forceN _ (fun n => k (.ofNat n)) = _
    rw [forceN_eq]
  · change forceN _ (fun n => k (.negSucc n)) = _
    rw [forceN_eq]

@[local simp] lemma step_eval (i) (p q) :
    eval s v (step i p q) = v i * eval s v p + eval s v q := by
  cases p <;> simp [step, eval]

@[local simp] lemma mk_eval (e) (a b) :
    eval s v (mk e a b) = (a + b * s) / 2 ^ e := by
  simp only [mk, forceI_eq, forceN_eq]
  cases h : (a == 0 && b == 0)
  · simp [eval]
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    simp [h, eval]

lemma neg_eval (p) : eval s v (neg p) = -eval s v p := by
  induction p with
  | zero => simp [neg, eval]
  | c e a b =>
      simp [neg, eval]
      ring
  | x i p q hp hq =>
      change eval s v (step i (neg p) (neg q)) = _
      simp [hp, hq, eval]
      ring

variable [CharZero R]
private lemma cadd_eval (e f : ℕ) (a b r t : ℤ) :
    eval s v (cadd e a b f r t) = eval s v (c e a b) + eval s v (c f r t) := by
  unfold cadd
  cases h : Nat.ble e f
  · have hef : f ≤ e := le_of_not_ge (fun he => Bool.false_ne_true (h.symm.trans (Nat.ble_eq.mpr he)))
    simp [eval, pow_sub₀ (2 : R) two_ne_zero hef]
    field_simp
    ring
  · have hef := Nat.le_of_ble_eq_true h
    simp [eval, pow_sub₀ (2 : R) two_ne_zero hef]
    field_simp
    ring

lemma add_eval (p z) : eval s v (add p z) = eval s v p + eval s v z := by
  induction p generalizing z with
  | zero => simp [add, eval]
  | c e a b =>
    induction z with
    | zero => simp [add, eval]
    | c => exact cadd_eval ..
    | x j r t _ ht =>
        change eval s v (step j r (add (c e a b) t)) = _
        simp only [step_eval, ht, eval]
        ring
  | x i p q hp hq =>
    induction z with
    | zero => simp [add, eval]
    | c f a b =>
        change eval s v (step i p (add q (c f a b))) = _
        simp only [step_eval, hq, eval]
        ring
    | x j r t _ ht =>
        change eval s v (Bool.rec
            (Bool.rec
              (step i p (add q (x j r t)))
              (step j r (add (x i p q) t))
              (Nat.ble i j))
            (step i (add p r) (add q t))
            (Nat.beq i j)) = _
        cases h : Nat.beq i j
        · cases Nat.ble i j
          · simp only [step_eval, hq, eval]
            ring
          · simp only [step_eval, ht, eval]
            ring
        · obtain rfl := Nat.eq_of_beq_eq_true h
          simp only [step_eval, hp, hq, eval]
          ring

lemma mul_eval (hs : s ^ 2 = 2) (p z) : eval s v (mul p z) = eval s v p * eval s v z := by
  induction p generalizing z with
  | zero => simp [mul, eval]
  | c e a b =>
    induction z with
    | zero => simp [mul, eval]
    | c f r t =>
        change eval s v (cmul e a b f r t) = _
        simp [cmul, eval, pow_add]
        field_simp
        linear_combination -(b : R) * t * hs
    | x j r t hr ht =>
        change eval s v (step j (mul (c e a b) r) (mul (c e a b) t)) = _
        simp only [step_eval, hr, ht, eval]
        ring
  | x i p q hp hq =>
    induction z with
    | zero => simp [mul, eval]
    | c f a b =>
        change eval s v (step i (mul p (c f a b)) (mul q (c f a b))) = _
        simp only [step_eval, hp, hq, eval]
        ring
    | x j r t hr ht =>
        change eval s v (Bool.rec
            (Bool.rec
              (step i (mul p (x j r t)) (mul q (x j r t)))
              (step j (mul (x i p q) r) (mul (x i p q) t))
              (Nat.ble i j))
            (step i (add (mul p (x j r t)) (mul q r)) (mul q t))
            (Nat.beq i j)) = _
        cases h : Nat.beq i j
        · cases Nat.ble i j
          · simp only [step_eval, hp, hq, eval]
            ring
          · simp only [step_eval, hr, ht, eval]
            ring
        · obtain rfl := Nat.eq_of_beq_eq_true h
          simp only [step_eval, add_eval, hp, hq, eval]
          ring

end Mill.P

namespace Mill
open P
variable [Field R] [CharZero R] {k : Ink R} (h : k.Ok) (v : ℕ → R)

def read (h : k.Ok) (v : ℕ → R) : Mor P R where
  fn := eval k.s v
  zero := by change eval _ _ zero = _; simp [eval]
  one := by change eval _ _ (mk ..) = _; simp [mk_eval]
  add := add_eval _ _
  neg := neg_eval _ _
  mul := mul_eval _ _ h.sq
  sub x y := by
    change eval _ _ (add x (neg y)) = _
    rw [add_eval, neg_eval, sub_eq_add_neg]
  natCast n := by change eval _ _ (mk ..) = _; simp [mk_eval]

lemma read_var (i) : (read h v).fn (.var i) = v i := by
  rw [var, forceN_eq]
  let φ := read h v
  exact (step_eval ..).trans (show v i * φ.fn 1 + φ.fn 0 = _ from by rw [φ.one, φ.zero, mul_one, add_zero])

lemma read_half : (read h v).fn .half = k.h := by simp [h.half, read, half, mk_eval]

lemma read_rt : (read h v).fn .rt = k.s := by simp [read, rt, mk_eval]

lemma read_ok (p : P) (hp : p.ok = true) : (read h v).fn p = 0 := by
  cases p
  exact (read h v).zero
  all_goals cases hp

end Mill

/-! ## Constraint checking -/

namespace Mill

def checkAll (p : Row → Bool) :=
  let slot i := p (.leaf i) && p (.pair i)
  slot 0 && slot 1 && slot 2

def checkVec (v : Vec P) := v.1.ok && v.2.ok
def checkMat (b : Sq 2 P) :=
  (b 0 0).ok && (b 0 1).ok && (b 1 0).ok && (b 1 1).ok
def checkNull (b : Sq 4 P) :=
  (b 0 0).ok && checkVec (uy b) && checkMat (yy b)

lemma checkAll_ok (p) (h : checkAll p = true) (r) : p r = true := by
  simp only [checkAll, Bool.and_eq_true] at h
  cases r <;> rename_i i <;> fin_cases i <;> simp_all

variable [Field R] [CharZero R] {k : Ink R} (h : k.Ok) (v : ℕ → R)
local notation "φ" => read h v

lemma checkVec_ok (x) (e : checkVec x = true) : (φ).vec x = 0 := by
  simp only [checkVec, Bool.and_eq_true] at e
  exact Prod.ext (read_ok h v _ e.1) (read_ok h v _ e.2)

lemma checkMat_ok (b) (e : checkMat b = true) : (φ).mat b = 0 := by
  simp only [checkMat, Bool.and_eq_true] at e
  ext i j
  apply read_ok h v
  fin_cases i <;> fin_cases j <;> simp_all

lemma checkNull_ok (b) (e : checkNull b = true) : Null ((φ).mat b) := by
  simp only [checkNull, Bool.and_eq_true] at e
  exact ⟨read_ok h v _ e.1.1, checkVec_ok h v _ e.1.2, checkMat_ok h v _ e.2⟩

lemma check_eq (a b : P) (e : (a - b).ok = true) : (φ).fn a = (φ).fn b := by
  rw [← sub_eq_zero, ← (φ).sub]
  exact read_ok h v _ e

lemma checkVec_eq (a b) (e : checkVec (a - b) = true) : (φ).vec a = (φ).vec b := by
  rw [← sub_eq_zero, ← (φ).vec_sub]
  exact checkVec_ok h v _ e

lemma checkMat_eq (a b) (e : checkMat (a - b) = true) : (φ).mat a = (φ).mat b := by
  rw [← sub_eq_zero, ← (φ).mat_sub]
  exact checkMat_ok h v _ e

end Mill

/-! ## Linear test -/

namespace Mill

def trace [Add R] (x : Sq 2 R) := x 0 0 + x 1 1
def mat (d start : ℕ) : Sq d P :=
  Matrix.of fun i j => P.var (start + i.val * d + j.val)
def vec (n : ℕ) : Vec P := (.var n, .var (n + 1))
def mixed (n : ℕ) : Mixed P := ⟨.var n, vec (n + 1)⟩

namespace Linear

def r := P.var 0
def t := P.var 1
def m := mixed 2
def a := mat 2 5
def v := mat 2 9
def b : Ground P := ⟨mat 2 13, .var 17, mat 4 18⟩

def output := waveLinear P.half b r t
def factor := -P.half * r * r

def checkAllThree : Bool :=
  (output ⟨m, a, v⟩ 0 0 - factor * trace a).ok &&
  checkVec (uy (output ⟨m, 0, v⟩) - sc factor m.vy) &&
  checkMat (yy (output ⟨⟨m.vv, 0⟩, 0, v⟩) -
    (flat r vᵀ + unit (factor * m.vv - r * trace v)))

theorem checked : checkAllThree = true := by decide +kernel

end Linear

def loadMat {d} [NeZero d] (x : Sq d R) (n : ℕ) := x (Fin.ofNat d (n / d)) (Fin.ofNat d n)
def loadVec (x : Vec R) (n : ℕ) := if n = 0 then x.1 else x.2
def loadMixed (x : Mixed R) (n : ℕ) := if n = 0 then x.vv else loadVec x.vy (n - 1)

variable [Field R] [CharZero R] {k : Ink R}

lemma read_mat (h : k.Ok) (v) {d} (n) {x : Sq d R}
    (e : ∀ i j, v (n + i.val * d + j.val) = x i j) :
    (read h v).mat (mat d n) = x := by
  ext i j
  exact (read_var h v _).trans (e i j)

lemma read_vec (h : k.Ok) (v) (n) : (read h v).vec (vec n) = (v n, v (n + 1)) := by
  simp [vec, Mor.make_vec, read_var]

lemma read_mixed (h : k.Ok) (v) (n) : (read h v).mixed (mixed n) =
    ⟨v n, v (n + 1), v (n + 1 + 1)⟩ := by
  simp [mixed, Mor.make_mixed, read_vec, read_var]

lemma read_trace (h : k.Ok) (v) (x) :
    (read h v).fn (trace x) = trace ((read h v).mat x) :=
  (read h v).add _ _

namespace Linear

theorem laws (h : k.Ok) (B : Ground R) (r' t' : R) (M : Mixed R) (A V : Sq 2 R) :
    let w := waveLinear k.h B r' t'
    let s := -k.h * r' * r'
    w ⟨M, A, V⟩ 0 0 = s * trace A ∧
    uy (w ⟨M, 0, V⟩) = sc s M.vy ∧
    yy (w ⟨⟨M.vv, 0⟩, 0, V⟩) =
      flat r' Vᵀ + unit (s * M.vv - r'*trace V) := by
  let env : ℕ → R := fun i =>
    if i = 0 then r' else if i = 1 then t'
    else if i < 5 then loadMixed M (i - 2)
    else if i < 9 then loadMat A (i - 5)
    else if i < 13 then loadMat V (i - 9)
    else if i < 17 then loadMat B.step (i - 13)
    else if i = 17 then B.uv else loadMat B.acc (i - 18)
  have er : (read h env).fn r = r' := read_var _ _ _
  have et : (read h env).fn t = t' := read_var _ _ _
  have em : (read h env).mixed m = M := read_mixed _ _ _
  have ea : (read h env).mat a = A := read_mat _ _ _ (by intro i j; fin_cases i <;> fin_cases j <;> rfl)
  have ev : (read h env).mat v = V := read_mat _ _ _ (by intro i j; fin_cases i <;> fin_cases j <;> rfl)
  have eb : (read h env).ground b = B := by
    rw [b, Mor.make_ground]
    change _ = Ground.mk B.step B.uv B.acc
    congr 1
    · apply read_mat; intro i j; fin_cases i <;> fin_cases j <;> rfl
    · exact read_var _ _ _
    · apply read_mat; intro i j; fin_cases i <;> fin_cases j <;> rfl
  have j := checked
  simp only [checkAllThree, Bool.and_eq_true] at j
  have z := And.intro (check_eq h env _ _ j.1.1) (And.intro
    (checkVec_eq h env _ _ j.1.2) (checkMat_eq h env _ _ j.2))
  simp only [output, factor, Mor.map_at, Mor.map_yy, Mor.map_uy, Mor.map_waveLinear,
    read_half, eb, er, et, Mor.make_face, em, ea, ev, Mor.make_mixed, Mor.map_vv, Mor.map_vy,
    Mor.mat_zero, Mor.vec_zero, Mor.mat_add, Mor.map_flat, Mor.mat_transpose, Mor.map_sc,
    Mor.map_unit, Mor.mul, Mor.sub, Mor.neg, read_trace] at z
  exact z

end Linear
end Mill

/-! ## Solving linear constraints -/

section
variable [Field R] [CharZero R] {k : Ink R}
variable (h : k.Ok) {r t : R} (hr : r ≠ 0)

include h hr

private lemma factor_ne : -k.h * r * r ≠ 0 := by rw [h.half]; exact mul_ne_zero (mul_ne_zero (by simp) hr) hr

variable {b : Ground R} {x : Face R}
variable (hw : Null (waveLinear k.h b r t x))
include hw

theorem Null.trace_zero : x.yy.trace = 0 := by
  have e := (Mill.Linear.laws h b r t x.mixed x.yy x.vel).1
  have u := hw.uu
  have v := (mul_eq_zero.mp (e.symm.trans u)).resolve_left (factor_ne h hr)
  simpa [Matrix.trace, Fin.sum_univ_two, Mill.trace] using v

theorem Null.vy_zero (hy : x.yy = 0) : x.mixed.vy = 0 := by
  have e := (Mill.Linear.laws h b r t x.mixed x.yy x.vel).2.1
  rw [← hy] at e
  exact (smul_eq_zero.mp (show (-k.h * r * r) • x.mixed.vy = 0 from
    e.symm.trans hw.uy)).resolve_left (factor_ne h hr)

theorem Null.rigid (hy : x.yy = 0) (ht : x.vel.trace = 0) :
    x.mixed = 0 ∧ x.vel = 0 := by
  have v := hw.vy_zero h hr hy
  have e := (Mill.Linear.laws h b r t x.mixed x.yy x.vel).2.2
  rw [← v, ← hy] at e
  have q := e.symm.trans hw.yy
  have t0 : Mill.trace x.vel = 0 := by simpa [Matrix.trace, Fin.sum_univ_two, Mill.trace] using ht
  rw [t0, mul_zero, sub_zero] at q
  let a := -k.h * r * r * x.mixed.vv
  change r • x.velᵀ + unit a = 0 at q
  have tr := congrArg Matrix.trace q
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_transpose, ht, smul_zero, zero_add] at tr
  have ha : a = 0 := by simpa [Matrix.trace, Fin.sum_univ_two, unit, form, ← two_mul] using tr
  have vv := (mul_eq_zero.mp ha).resolve_left (factor_ne h hr)
  have un : unit a = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [ha, unit, form]
  rw [un, add_zero] at q
  refine ⟨?_, ?_⟩
  · change Mixed.mk x.mixed.vv x.mixed.vy = 0
    rw [vv, v]; rfl
  · exact Matrix.transpose_eq_zero.mp ((smul_eq_zero.mp q).resolve_left hr)

end

/-! ## Comparing two patches

For a proper row r, if two patches agree at all lower degrees then
their difference at r obeys the linearized constraint. We prove this
directly because all the formulas are polynomial. (When r is a leaf
just the backgrounds must agree; when r is a pair we ask also for all
leaves, a little more than strictly needed.)
-/

def Row.isPair : Row → Prop
  | .leaf _ => False
  | .pair _ => True

namespace Gap
open Unroll

variable [CommRing R]

/-- Matching lower degrees; difference at r given by leaf zero of
a third slot, with common background. -/
structure Diff (r : Row) (a b d : Slot R) : Prop where
  left : a.root = d.root
  right : b.root = d.root
  low : r.isPair → ∀ i, a.leaf i = b.leaf i
  row : a.row r - b.row r = d.leaf 0

namespace Diff

variable {r : Row} {a b d a' b' d' : Slot R}
variable (h : Diff r a b d) (j : Diff r a' b' d')

lemma base (s : R) : Diff r (.base s) (.base s) (.base s) :=
  ⟨rfl, rfl, fun _ _ => rfl, sub_self _⟩

lemma neg (h : Diff r a b d) : Diff r (-a) (-b) (-d) := by
  refine ⟨congrArg (- ·) h.left, congrArg (- ·) h.right, fun e i => congrArg (- ·) (h.low e i), ?_⟩
  rw [Slot.leaf_neg, ← h.row]
  cases r <;> simp [Slot.row, Row.pick] <;> ring

include h j
lemma add : Diff r (a + a') (b + b') (d + d') := by
  constructor
  · simp [h.left, j.left]
  · simp [h.right, j.right]
  · intro e i; simp [h.low e, j.low e]
  · rw [Slot.leaf_add, ← h.row, ← j.row]
    cases r <;> simp [Slot.row, Row.pick] <;> ring

lemma sub : Diff r (a - a') (b - b') (d - d') := by
  constructor
  · simp [h.left, j.left]
  · simp [h.right, j.right]
  · intro e i; simp [h.low e, j.low e]
  · rw [Slot.leaf_sub, ← h.row, ← j.row]
    cases r <;> simp [Slot.row, Row.pick] <;> ring

lemma mul : Diff r (a * a') (b * b') (d * d') := by
  constructor
  · simp [Slot.root_mul, h.left, j.left]
  · simp [Slot.root_mul, h.right, j.right]
  · intro e i
    simp [Slot.leaf_mul, h.left, h.right, j.left, j.right, h.low e, j.low e]
  · rw [Slot.leaf_mul, ← j.row, ← h.row]
    cases r with
    | leaf i =>
      simp [Slot.row, Row.pick, Slot.leaf_mul, h.left, h.right, j.left, j.right]; ring
    | pair i =>
      simp [Slot.row, Row.pick, Slot.pair_mul, h.left, h.right, j.left, j.right,
        h.low trivial, j.low trivial]
      ring

end Diff

variable {r : Row}
lemma sum {x y z : Fin 4 → Slot R} (h : ∀ i, Diff r (x i) (y i) (z i)) :
    Diff r (sum4 x) (sum4 y) (sum4 z) :=
  ((h 0).add (h 1)).add ((h 2).add (h 3))

def Mat (r : Row) (x y z : Sq 4 (Slot R)) :=
  ∀ i j, Diff r (x i j) (y i j) (z i j)

variable {x y z x' y' z' : Sq 4 (Slot R)}

lemma Mat.sub (h : Mat r x y z) (h' : Mat r x' y' z') : Mat r (x - x') (y - y') (z - z') :=
  fun i j => (h i j).sub (h' i j)

lemma Mat.neg (h : Mat r x y z) : Mat r (-x) (-y) (-z) :=
  fun i j => (h i j).neg

lemma Mat.mul (h : Mat r x y z) (h' : Mat r x' y' z') : Mat r (mm x x') (mm y y') (mm z z') :=
  fun i j => sum fun k => (h i k).mul (h' k j)

lemma Mat.inv (h : Mat r x y z) : Mat r (inverse x) (inverse y) (inverse z) := by
  have m : Mat (R := R) r mink mink mink := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [mink]
    all_goals first | exact Diff.base 0 | exact (Diff.base 1).neg | exact Diff.base 1
  have d := m.mul (h.sub m)
  exact m.sub (d.mul (m.sub (d.mul (m.sub (d.mul m)))))

variable (h : R)
local notation "s" => Slot.base h

lemma gam {x₁ y₁ z₁}
    (u : Mat r x y z) (d : ∀ i, Mat r (x₁ i) (y₁ i) (z₁ i)) (i j k) :
    Diff r (gamma s x x₁ i j k) (gamma s y y₁ i j k) (gamma s z z₁ i j k) :=
  (Diff.base h).mul (sum fun a => (u i a).mul (((d j k a).add (d k j a)).sub (d a j k)))

lemma einDiff {p q t : RJet (Slot R)}
    (m : Mat r p.g q.g t.g)
    (d : ∀ i, Mat r (p.d i) (q.d i) (t.d i))
    (dd : ∀ i j, Mat r (p.dd i j) (q.dd i j) (t.dd i j)) :
    Mat r (ein s p) (ein s q) (ein s t) := by
  have u := m.inv
  have g := gam h u d
  have dg i j k l := (gam h u (dd i) j k l).add (gam h ((u.mul (d i)).mul u).neg d j k l)
  have rc : Mat r (ricci s p (inverse p.g)) (ricci s q (inverse q.g)) (ricci s t (inverse t.g)) :=
    fun j l => sum fun i => ((dg i i l j).sub (dg l i i j)).add
      (sum fun a => ((g i i a).mul (g a l j)).sub ((g i l a).mul (g a i j)))
  have tr := (Diff.base h).mul (sum fun i => sum fun j => (u i j).mul (rc i j))
  exact fun i j => (rc i j).sub (tr.mul (m i j))

end Gap

instance [Sub R] : Sub (RJet R) := ⟨fun x y => ⟨x.g - y.g, x.d - y.d, x.dd - y.dd⟩⟩

private lemma Gap.result [CommRing R] {r : Row} {x y z : Sq 4 (Slot R)}
    (a : Gap.Mat r x y z) : rows r x - rows r y = rows (.leaf 0) z := by
  ext i j; exact (a i j).row

theorem compare_rows [CommRing R] (h : R) (r : Row) (p q : Patch R)
    (hr : p.root = q.root) (hl : r.isPair → p.leaf = q.leaf) :
    rows r (p.response h) - rows r (q.response h) =
      single h p.root (p.row r - q.row r) := by
  let t := repeatLeaf p.root (p.row r - q.row r)
  have get (f : RJet R → R) (hf : ∀ x y, f (x - y) = f x - f y) :
      Gap.Diff r (p.get f) (q.get f) (t.get f) := by
    refine ⟨rfl, congrArg f hr.symm, fun b i => congrArg f (congrFun (hl b) i), ?_⟩
    cases r <;> exact (hf _ _).symm
  have a : Gap.Mat r (p.response h) (q.response h) (t.response h) :=
    Gap.einDiff h (p := p.bundle) (q := q.bundle) (t := t.bundle)
      (fun i j => get (fun x => x.g i j) (fun _ _ => rfl))
      (fun i j k => get (fun x => x.d i j k) (fun _ _ => rfl))
      (fun i j k l => get (fun x => x.dd i j k l) (fun _ _ => rfl))
  exact Gap.result a

@[ext] lemma Mixed.ext {m n : Mixed R} (a : m.vv = n.vv) (b : m.vy = n.vy) : m = n := by
  cases m; cases n; cases a; cases b; rfl

lemma Face.ext {x y : Face R}
    (a : x.mixed = y.mixed) (b : x.yy = y.yy) (c : x.vel = y.vel) : x = y := by
  cases x; cases y; cases a; cases b; cases c; rfl

lemma RJet.ext {p q : RJet R}
    (a : p.g = q.g) (b : p.d = q.d) (c : p.dd = q.dd) : p = q := by
  cases p; cases q; cases a; cases b; cases c; rfl

instance [Sub R] : Sub (Mixed R) := ⟨fun m n => ⟨m.vv - n.vv, m.vy - n.vy⟩⟩
instance [Sub R] : Sub (Face R) := ⟨fun x y => ⟨x.mixed - y.mixed, x.yy - y.yy, x.vel - y.vel⟩⟩

section
variable [CommRing R]

lemma block_sub (a b : R) (m n : Mixed R) (x y) :
    block a m x - block b n y = block (a - b) (m - n) (x - y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block]
  all_goals rfl

lemma mode_sub (r t : R) (g g' v v' a a') :
    mode r t g v a - mode r t g' v' a' =
      mode r t (g - g') (v - v') (a - a') := by
  refine RJet.ext rfl ?_ ?_
  · change (mode ..).d - (mode ..).d = _
    funext i; ext k l
    by_cases h : i = 1 <;> simp [mode, h, mul_sub]
  · change (mode ..).dd - (mode ..).dd = _
    funext i j; ext k l
    by_cases h : i = 1 <;> by_cases p : j = 1 <;> simp [mode, h, p, mul_sub]
    split <;> simp

lemma Face.jet_sub (r t : R) (x y) (z) :
    Face.jet r t x z - Face.jet r t y z = (x - y).jet r t 0 := by
  have a : z.vel - z.vel = 0 := Mixed.ext (sub_self _) (sub_self _)
  rw [Face.jet, Face.jet, mode_sub, block_sub, block_sub, sub_self, a, sub_self]
  rfl

lemma Null.sub {p q : Sq 4 R} (hp : Null p) (hq : Null q) : Null (p - q) where
  uu := by simp [hp.uu, hq.uu]
  uy := by change Score.uy p - Score.uy q = 0; rw [hp.uy, hq.uy, sub_self]
  yy := by change Cubic.yy p - Cubic.yy q = 0; rw [hp.yy, hq.yy, sub_self]

theorem difference {h : R} {r : Row} {p q : Patch R}
    {b : Ground R} {s t : R} {x y : Face R} {z : Tail R}
    (bp : p.root = b.jet) (bq : q.root = b.jet)
    (hl : r.isPair → p.leaf = q.leaf)
    (rp : p.row r = x.jet s t z) (rq : q.row r = y.jet s t z)
    (np : Null (rows r (p.response h))) (nq : Null (rows r (q.response h))) :
    Null (waveLinear h b s t (x - y)) := by
  have a := np.sub nq
  rw [compare_rows h r p q (bp.trans bq.symm) hl, bp, rp, rq, Face.jet_sub] at a
  exact a
end

/-! ## Nonlinear test -/

namespace Mill

def tail (p : ℕ) : Tail P :=
  ⟨mixed p, mat 4 (p + 3)⟩

def loadTail (x : Tail R) (n : ℕ) :=
  if n < 3 then loadMixed x.vel n else loadMat x.acc (n - 3)

variable [Field R] [CharZero R]

lemma read_tail {k : Ink R} (h : k.Ok) (v) (p : ℕ) (x : Tail R)
    (e : ∀ n, n < 19 → v (p + n) = loadTail x n) :
    (read h v).tail (tail p) = x := by
  have a : (read h v).mixed (mixed p) = x.vel := by
    rw [read_mixed]
    exact Mixed.ext (e 0 (by decide)) (Prod.ext (e 1 (by decide)) (e 2 (by decide)))
  have b : (read h v).mat (mat 4 (p + 3)) = x.acc := by
    apply read_mat; intro i j
    simp only [Nat.add_assoc]
    rw [e _ (by omega)]
    fin_cases i <;> fin_cases j <;> rfl
  rw [tail, Mor.make_tail, a, b]

namespace Stamp

def ink : Ink P := ⟨P.half, P.rt⟩
def scale : Scale P := ⟨P.var 12, P.var 13, P.var 14, P.var 15⟩
def t := P.var 16
def u (i : Fin 3) := vec (2 * i.val)
def q (i : Fin 3) := vec (6 + 2 * i.val)
def w (i : Fin 3) := tail (34 + 19 * i.val)
def n (i : Fin 3) := tail (91 + 19 * i.val)

def out := (ink.board scale t u q (P.var 17) (mat 4 18) w n).response ink.h

def certificate : Bool :=
  checkAll (fun r => checkNull (rows r out)) &&
  checkMat (yy (cubic out) - ink.force scale t u q)

-- The nonlinear identity is moderately expensive: kernel reduction
-- of a cubic symbolic Einstein - tensor calculation.

set_option maxHeartbeats 5000000 in
theorem checked : certificate = true := by decide +kernel

variable {k : Ink R}

lemma decode (h : k.Ok) (v : ℕ → R) :
    let f := read h v
    (∀ r, Null (rows r (f.slot.mat out))) ∧
    yy (cubic (f.slot.mat out)) = f.mat (ink.force scale t u q) := by
  have ok := checked
  rw [certificate, Bool.and_eq_true] at ok
  obtain ⟨a, b⟩ := ok
  constructor
  · intro r
    rw [← Mor.map_rows]
    exact checkNull_ok _ _ _ (checkAll_ok _ a r)
  · have map_cubic (p) :
        (read h v).mat (cubic p) = cubic ((read h v).slot.mat p) := rfl
    rw [← map_cubic, ← Mor.map_yy]
    exact checkMat_eq _ _ _ _ b

variable (e : Scale R) (t' : R) (u' q' : Fin 3 → Vec R) (uv : R) (acc : Sq 4 R)
variable (w' n' : Fin 3 → Tail R)

def env (i : ℕ) : R :=
  let tailRun (f : Fin 3 → Tail R) j := loadTail (f (Fin.ofNat 3 (j / 19))) (j % 19)
  if i < 6 then loadVec (u' (Fin.ofNat 3 (i / 2))) (i % 2)
  else if i < 12 then loadVec (q' (Fin.ofNat 3 (i / 2))) (i % 2)
  else if i = 12 then e.a else if i = 13 then e.b
  else if i = 14 then e.c else if i = 15 then e.l
  else if i = 16 then t' else if i = 17 then uv
  else if i < 34 then loadMat acc (i - 18)
  else if i < 91 then tailRun w' (i - 34) else tailRun n' (i - 91)

local notation "v" => env e t' u' q' uv acc w' n'

omit [Field R] [CharZero R] in
lemma tails_w (i : Fin 3) (j : ℕ) (hj : j < 19) :
    v (34 + 19 * i.val + j) = loadTail (w' i) j := by
  simp only [env]
  repeat rw [ite_eq_right (by omega)]
  rw [ite_eq_left (by omega)]
  congr 1
  · congr 1
    apply Fin.ext
    simp; omega
  · omega

omit [Field R] [CharZero R] in
lemma tails_n (i : Fin 3) (j : ℕ) (hj : j < 19) :
    v (91 + 19 * i.val + j) = loadTail (n' i) j := by
  simp only [env]
  repeat rw [ite_eq_right (by omega)]
  congr 1
  · congr 1
    apply Fin.ext
    simp; omega
  · omega

variable (h : k.Ok)
local notation "f" => read h v

include h in
lemma certify :
    let g := (k.board e t' u' q' uv acc w' n').response k.h
    (∀ r, Null (rows r g)) ∧ yy (cubic g) = k.force e t' u' q' := by
  have hi : (f).ink ink = k := by simp [Mor.ink, ink, read_half, read_rt]
  have he : (f).scale scale = e := by simp [Mor.scale, scale, read_var]; rfl
  have ht : (f).fn t = t' := read_var _ _ _
  have hu i : (f).vec (u i) = u' i := by rw [u, read_vec]; fin_cases i <;> rfl
  have hq i : (f).vec (q i) = q' i := by rw [q, read_vec]; fin_cases i <;> rfl
  have huv : (f).fn (.var 17) = uv := read_var _ _ _
  have ha : (f).mat (mat 4 18) = acc := by
    apply read_mat; intro i j; fin_cases i <;> fin_cases j <;> rfl
  have hw i : (f).tail (w i) = w' i := read_tail _ _ _ _ (tails_w _ _ _ _ _ _ _ _ _)
  have hn i : (f).tail (n i) = n' i := read_tail _ _ _ _ (tails_n _ _ _ _ _ _ _ _ _)
  have a := decode h v
  simp only [out, Mor.map_response, Mor.map_board, Mor.map_h, Mor.map_force,
    hi, he, ht, hu, hq, huv, ha, hw, hn] at a
  exact a

end Stamp
end Mill

/-- The normalized candidate board solves all proper constraints.
Moreover, the cubic screen response is precisely `Ink.force`. -/
theorem board_solution [Field R] [CharZero R] {k : Ink R}
    (h : k.Ok) (e : Scale R) (t : R) (u q : Fin 3 → Vec R)
    (uv : R) (acc : Sq 4 R) (w n : Fin 3 → Tail R) :
    let g := (k.board e t u q uv acc w n).response k.h
    (∀ r, Null (rows r g)) ∧ yy (cubic g) = k.force e t u q :=
  Mill.Stamp.certify e t u q uv acc w n h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Plane.Score
