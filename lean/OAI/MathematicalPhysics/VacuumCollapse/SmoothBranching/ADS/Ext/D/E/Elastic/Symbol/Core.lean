module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Gen.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Shape
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Plane symbol: coordinates and polynomial data

See F D5. This file gives the symbol configuration spaces
and coordinate polynomials used to form it on a cloth of elastic transactions,
and on one or two edges. It also includes the denominators used to regularize
the action tree factors in the symbol.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Symbol

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

open scoped Matrix
open MvPolynomial

/-- A real (or field-valued) sample of kinematic data. For each leg:
X slope, Z slope, weight. -/
abbrev Sample (L R : Type) := L × Fin 3 → R

namespace Sample

variable {L L' R : Type}

def along (s : Sample L R) (e : L' → L) : Sample L' R :=
  fun c => s (e c.1, c.2)

def make (x z w : L → R) : Sample L R :=
  fun c => ![x c.1, z c.1, w c.1] c.2

def x (s : Sample L R) (i : L) := s (i, 0)
def z (s : Sample L R) (i : L) := s (i, 1)
def w (s : Sample L R) (i : L) := s (i, 2)

def scale [Mul R] (s : Sample L R) (b : R) : Sample L R :=
  make s.x s.z (fun i => b * s.w i)

end Sample

/-- Minkowski metric in order U,Z,X,s. -/
def eta {R : Type} [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  !![0,0,0,-1; 0,1,0,0; 0,0,1,0; -1,0,0,0]

namespace Sample

variable {L R : Type}

section Plane
variable [CommRing R] [Algebra ℚ R] (s : Sample L R)

def cost (i : L) : R :=
  EE.half * (s.z i ^ 2 + s.x i ^ 2)

/-- Covariant velocity, cf. `Gen.Core`. -/
def velocity (i : L) : Fin 2 → R := ![-s.z i, -s.x i]

/-- Plane covector. -/
def p (i : L) : Fin 4 → R :=
  ![1, -s.z i, -s.x i, s.cost i]

/-- Dual null vector. -/
def k (i : L) : Fin 4 → R :=
  ![-s.cost i, -s.z i, -s.x i, -1]

def moment (I : Finset L) : Fin 4 → R :=
  ∑ i ∈ I, s.w i • s.p i

def long (I : Finset L) := ∑ i ∈ I, s.w i

def square (I : Finset L) : R :=
  s.moment I ⬝ᵥ (eta *ᵥ s.moment I)

def four (j : Fin 4 ↪ L) : R :=
  (Matrix.of fun a b => s.k (j a) b).det

end Plane

section Tree
variable [Fintype L] [DecidableEq L] [Field R] [CharZero R]

/-- Action on unit basis polarizations (here normalized to squared norm two). -/
def action (s : Sample L R) : Gen.Word L → R :=
  Gen.row 1 1 1 s.velocity s.w Finset.univ

/-- Optical row on a chosen half etc. -/
def optic (s : Sample L R) (H : Finset L) : Gen.Word L → R :=
  Gen.opticRow 1 1 1 s.velocity s.w H

end Tree

end Sample

/-! ## Denominators -/

variable {L R : Type} [Fintype L] [DecidableEq L]

abbrev Subset₁ (L : Type) [Fintype L] :=
  {I : Finset L // 1 ≤ I.card ∧ I.card + 1 ≤ Fintype.card L}

abbrev Subset₂ (L : Type) [Fintype L] :=
  {I : Finset L // 2 ≤ I.card ∧ I.card + 2 ≤ Fintype.card L}

namespace Sample

variable [CommRing R] [Algebra ℚ R]

/-- Squares on all virtual subedges. -/
def den (s : Sample L R) : R :=
  ∏ I : Subset₂ L, s.square I.1

def denOptic (s : Sample L R) (H : Finset L) : R :=
  (∏ I ∈ H.powerset with 2 ≤ I.card, s.square I) *
  (∏ I ∈ H.powerset with 2 ≤ I.card ∧ I ≠ H, s.long I)

end Sample

/-- Polynomial ring on sample coordinates. -/
abbrev Poly (L : Type) := MvPolynomial (L × Fin 3) ℝ

def indets (L : Type) : Sample L (Poly L) := X

abbrev power (L : Type) [Fintype L] : ℕ := Tree.fee (Finset.univ (α := L)) * 2

/-- Action numerators. The liberal powers allow the identities to
hold everywhere, even across null subchannels. -/
class Quill where
  num {L : Type} [Fintype L] [DecidableEq L] :
    Gen.Word L → Poly L
  optic {L : Type} [Fintype L] [DecidableEq L] :
    Finset L → Gen.Word L → Poly L
  eval_num {L R : Type} [Fintype L] [DecidableEq L] [Field R] [CharZero R] [Algebra ℝ R]
    (s : Sample L R) (w : Gen.Word L) :
    aeval s (num w) = s.den ^ power L * s.action w
  eval_optic {L R : Type} [Fintype L] [DecidableEq L] [Field R] [CharZero R] [Algebra ℝ R]
    (s : Sample L R) (H : Finset L) (w : Gen.Word L) (h : 2 ≤ H.card) :
    aeval s (optic H w) = s.denOptic H ^ (Tree.fee H * 2) * s.optic H w

/-- Flattening minor obtained by varying a common polarization on
all but one leg. Rows index equation polarization, columns common inputs. -/
def flat (A : Gen.Word L → R) (i : L) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun b a => A (Function.update (fun _ => a) i b)

/-! ## Regularity denominator for the packet -/

open Place

variable {d : Dim} {k : Kind}

abbrev Word (d : Dim) := Gen.Word d.Part

def Sample.edge (s : Sample (d.Leg k) R) (e : d.Edge k) :=
  s.along (d.hit e)

def Sample.fiber (s : Sample (d.Leg k) R) (f : d.Fiber k) :=
  s.along (d.patch f)

abbrev Duo (d : Dim) := {p : d.Part × d.Part // p.1 ≠ p.2}

/-- Edge and fiber gap tests used in both the symbol and the higher order
equations. In particular, longitude includes singleton tests on weights. -/
inductive Gap (d : Dim) (k : Kind)
  | long (e : d.Edge k) (I : Subset₁ d.Part)
  | square (e : d.Edge k) (I : Subset₂ d.Part)
  | plus (e : d.Edge k)
  | flatten (e : d.Edge k) (i : d.Part)
  | sep (e : d.Edge k) (i : Duo d)
  | four (f : d.Fiber k) (j : Fin 4 ↪ d.Point)
  deriving Fintype, DecidableEq

def gap [Field R] [CharZero R] (s : Sample (d.Leg k) R) : Gap d k → R
  | .long e I => (s.edge e).long I.1
  | .square e I => (s.edge e).square I.1
  | .plus e => (s.edge e).action 0
  | .flatten e i => (flat (s.edge e).action i).det
  | .sep e i => (s.edge e).x i.1.1 - (s.edge e).x i.1.2
  | .four f j => (s.fiber f).four j

def Regular [Field R] [CharZero R] (s : Sample (d.Leg k) R) : Prop :=
  ∀ g, gap s g ≠ 0

/-- Variables in the symbolic computations. The extra variable will
stand for the reciprocal of the common denominator (`fuel`). -/
abbrev Slot (d : Dim) (k : Kind) := Option (d.Leg k × Fin 3)

/-- Polynomial realizations of tree entries and gap inverses. -/
structure Board (d : Dim) (k : Kind) where
  fuel : Poly (d.Leg k)
  action : d.Edge k → Word d → MvPolynomial (Slot d k) ℝ
  inv : Gap d k → MvPolynomial (Slot d k) ℝ

def Board.values (b : Board d k) [Field R] [Algebra ℝ R] (s : Sample (d.Leg k) R) :
    Slot d k → R
  | some i => s i
  | none => (aeval s b.fuel)⁻¹

structure Board.Works (b : Board d k) [Field R] [Algebra ℝ R] [CharZero R]
    (s : Sample (d.Leg k) R) : Prop where
  regular : Regular s
  action (e w) : aeval (b.values s) (b.action e w) = (s.edge e).action w
  inv (g) : aeval (b.values s) (b.inv g) = (gap s g)⁻¹

/-- Contract. One denominator per packet. -/
class Boards where
  board (d : Dim) (k : Kind) : Board d k
  works {d : Dim} {k : Kind} {R : Type} [Field R] [Algebra ℝ R] [CharZero R]
    (s : Sample (d.Leg k) R) (h : aeval s (board d k).fuel ≠ 0) :
    (board d k).Works s
  fires {d : Dim} {k : Kind} {R : Type} [Field R] [Algebra ℝ R] [CharZero R]
    (s : Sample (d.Leg k) R) (h : Regular s) :
    aeval s (board d k).fuel ≠ 0
  combine {d : Dim} {R : Type} [Field R] [Algebra ℝ R] [CharZero R] (s : Sample (d.Leg .loom) R) :
    aeval s (board d .loom).fuel =
      ∏ f : d.Fiber .loom, aeval (s.fiber f) (board d .square).fuel
  scale {d : Dim} {k : Kind} {R : Type} [Field R] [Algebra ℝ R] [CharZero R]
    (s : Sample (d.Leg k) R) (h : aeval s (board d k).fuel ≠ 0) (a : R) (ha : a ≠ 0) :
    ∃ n : ℕ, aeval (s.scale a) (board d k).fuel = a^n * aeval s (board d k).fuel

export Boards (board)

/-! ## Symbol entries

Base coordinates in order b,X,s. Intercepts in order X,b; normals
in the restrictions in this order. Missing fields:
pair of polarization indices (launch, equation). Missing equation:
twice-Einstein tensor paired with unscaled polarization.
-/

/-- First jet in the two normal variables. -/
abbrev Jet := Option (Fin 2)

/-- Differential indeterminates: three base derivations,
plus the auxiliary axial frequency. -/
abbrev Letters := Option (Fin 3)

/-- Rows of the system at the first jets. -/
inductive Row (d : Dim) (k : Kind)
  | miss (i : d.Leg k) (a b : Fin 2) (n : Jet)
  | stress (u v : Fin 4)
  deriving Fintype, DecidableEq

set_option synthInstance.maxSize 512 in
/-- Columns:
* missing field jet,
* joint profile with either a free value or one linear defect factor,
* compact metric,
* four cushions in the missing values, to make output unconstrained,
* passthrough in antisymmetric stresses (all stresses if not using them).
-/
inductive Col (d : Dim) (k : Kind)
  | miss (i : d.Leg k) (a b : Fin 2) (n : Jet)
  | joint (e : d.Edge k) (w : Word d) (g : Duo d) (t : Option (d.Part × Fin 2))
  | metric (u v : Fin 4)
  | cushion (j : Fin 4)
  | pass (u v : Fin 4)
  deriving Fintype, DecidableEq

def stars (d : Dim) : Fin 4 ↪ d.Point :=
  Classical.choice <| Function.Embedding.nonempty_of_card_le <| by
    simp [Dim.Point, Dim.Part]
    exact le_trans (by decide : 4 ≤ 40000 * 40000) (Nat.mul_le_mul d.big d.big)

/-- Four locations for the cushion variables on Looms. -/
def pin (d : Dim) : (k : Kind) → Fin 4 → d.Leg k
  | .loom, j => d.patch (k := .loom) 0 (stars d j)
  | _, _ => Classical.ofNonempty

/-- The intercept map on a chord. -/
def intercept {R : Type} [CommRing R] (x z : R) (a : Fin 3 → R) : Fin 2 → R :=
  ![a 1 - x * a 2, a 0 - z * a 2]

/-- Reading back b,X,s from a pair of intercepts. Uses slopes
of the first part and inverse X slope difference (first minus second). -/
def back {R : Type} [CommRing R] (x z i : R) (f g : Fin 2 → R) : Fin 3 → R :=
  let a := i * (g 0 - f 0)
  ![f 1 + z * a, f 0 + x * a, a]

/-- Data used to form the symbol. Normally obtained by polynomial expressions. -/
structure Staff (d : Dim) (k : Kind) (R : Type) where
  s : Sample (d.Leg k) R
  action : d.Edge k → Word d → R
  sep : d.Edge k → Duo d → R
  I : R

namespace Staff
variable [CommRing R] [Algebra ℚ R] (h : Staff d k R)

/-- Covector at symbol variables `y`. -/
def covector (y : Letters → R) : Fin 4 → R :=
  Fin.cons (h.I * y none) (fun a => y (some a))

/-- Symbolic jets on a restriction of a joint lift. The lift of f is f(b)
with b readback, optionally times a component of Y−intercept(b). -/
def read (e : d.Edge k) (g : Duo d) (t : Option (d.Part × Fin 2))
    (y : Letters → R) (p : d.Part) : Jet → R
  | none => if t.isSome then 0 else 1
  | some n =>
    let a := h.s.edge e
    let f (i : d.Part) (m : Fin 2) : R := if p = i ∧ n = m then 1 else 0
    let b := back (a.x g.1.1) (a.z g.1.1) (h.sep e g) (f g.1.1) (f g.1.2)
    match t with
    | none => ∑ j, b j * y (some j)
    | some (i,m) => f i m - intercept (a.x i) (a.z i) b m

/-- Symmetric matrix unit with symmetrization (factor 1/2). -/
def unit (u v : Fin 4) : Matrix (Fin 4) (Fin 4) R :=
  (EE.half : R) • (Matrix.single u v 1 + Matrix.single v u 1)

def pass (stress : Bool) (u v : Fin 4) : Matrix (Fin 4) (Fin 4) R :=
  if stress then Matrix.single u v 1 - Matrix.single v u 1
  else Matrix.single u v 1

/-- Action of a joint column on the open leg. -/
def flatten (e : d.Edge k) (w : Word d) (p : d.Part) (a b : Fin 2) : R :=
  if w p = a then h.action e (Function.update w p b) else 0

/-- Plane symbol entries.
Covector y uses derivatives (not frequencies) on the three base variables.
The fourth letter is axial frequency. -/
def entry (stress : Bool) (y : Letters → R) : Row d k → Col d k → R
  | .miss i a b n, .miss i' a' b' n' =>
    if i = i' ∧ a = a' ∧ b = b' ∧ n = n' then
      4 * h.I * h.s.w i * (h.covector y ⬝ᵥ h.s.k i)
    else 0
  | .miss i a b n, .joint e w g t =>
    if d.On e i then h.flatten e w (d.part i) a b * h.read e g t y (d.part i) n
    else 0
  | .miss i a b n, .cushion j =>
    if stress ∧ i = pin d k j ∧ a = 0 ∧ b = 0 ∧ n = none then 1 else 0
  | .stress u v, .miss i a b n =>
    if stress ∧ a = b ∧ n = none then
      -2 * (h.s.w i)^2 * h.s.k i u * h.s.k i v
    else 0
  | .stress u v, .metric u' v' =>
    if stress then -EE.symbol eta eta (h.covector y) (unit u' v') u v
    else 0
  | .stress u v, .pass u' v' => pass stress u' v' u v
  | _, _ => 0

end Staff

variable {S : Type}

def Staff.map (h : Staff d k R) (f : R → S) : Staff d k S :=
  ⟨f ∘ h.s, fun e => f ∘ h.action e, fun e => f ∘ h.sep e, f h.I⟩

abbrev PlaneRing (d : Dim) (k : Kind) := MvPolynomial (Slot d k) ℂ

/-- Symbol coefficients from formal samples and tree formulas. -/
def staff [Boards] (d : Dim) (k : Kind) : Staff d k (PlaneRing d k) where
  s i := X (some i)
  action e w := map (algebraMap ℝ ℂ) ((board d k).action e w)
  sep e g := map (algebraMap ℝ ℂ) ((board d k).inv (.sep e g))
  I := C Complex.I

/-- Matrix input to the minor construction. -/
def matrix [Boards] (d : Dim) (k : Kind) (stress : Bool) :
    Matrix (Row d k) (Col d k) (MvPolynomial Letters (PlaneRing d k)) :=
  Matrix.of <| ((staff d k).map C).entry stress X

/-- Reference substitution. -/
def subst [Boards] (s : Sample (d.Leg k) ℝ) : PlaneRing d k →ₐ[ℂ] ℂ :=
  aeval (algebraMap ℝ ℂ ∘ (board d k).values s)

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Symbol
