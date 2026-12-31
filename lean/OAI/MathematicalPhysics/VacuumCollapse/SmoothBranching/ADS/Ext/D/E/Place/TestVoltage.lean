module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.TestOnion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Material
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Chirp

/-!
# Tests on the actual placements

The packet placements in F.D3 (ADS annuli) can include challenges for
one-filler and reception tests. Here we set up a general interface for
those challenges.

* Surface tests: polynomial probes on a basic part, using conserved
  pilot momenta (e.g., can test tree-response polynomials).
* Tempest tests: more flexible determinant probes for filler payments;
  can test in the actual chamber configuration and as a function of τ.
  Each comes with an auxiliary one-variable polynomial in τ on the side;
  any desired connection with the test is simply proved in applications.

For a packet kind, some tests are not used (e.g., square in a star packet).
A common number `n` of tests is used, allowing padding by zero.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

namespace Voltage
open ZoomCalc
open scoped Matrix

variable [Request] [Design]

abbrev cap : ℕ := c 17

/-! ## Surface tests -/

section

variable [Zoom]

/-- Surface test sheet for a basic part.
Variables per leg: X-velocity, Z-velocity, pilot. -/
abbrev Surface (k : Kind) (n : ℕ) := Fin n → MvPolynomial (dims.Coord k) K

namespace Surface

variable {k : Kind} {n : ℕ}

def Valid (s : Surface k n) : Prop :=
  ∀ i, (s i).totalDegree ≤ cap

def Readable {α β : Type} [Reps α β] (s : α → Surface k n) : Prop :=
  ∀ i v, Lifts fun a => (s a i).coeff v

def mat (q : dims.Coord k → K) :=
  dims.moment (fun i => q (i,0)) (fun i => q (i,1)) .head

structure Regular (q : dims.Coord k → K) : Prop where
  size (v) : Price 0 (q v)
  law : mat q *ᵥ (fun i => q (i,2)) = 0
  rank : ∃ A : Matrix (Leg k) (dims.Row k) K, mat q * A = 1 ∧ ∀ i r, Price 0 (A i r)

variable [Forecast]

def Tuned (s : Surface k n) (b : Book) (vals : dims.Coord k → K) : Prop :=
  ∀ i, ∀ q : dims.Coord k → K, Regular q →
    ∀ t, Low t (MvPolynomial.eval q (s i)) →
    Low (t + b.i 9) (MvPolynomial.eval vals (s i))

def line {m : Menu} (L : Leg k → Line m) (c : dims.Coord k) : K :=
  ![(L c.1).vX, (L c.1).vZ, (L c.1).pilot] c.2

end Surface

/-- Offered basic layouts. A pair takes cut tests for its two feature
edges and square tests for each of its fillers. -/
abbrev Screen (n : ℕ) := ∀ k : Kind, Surface k n

namespace Screen

variable {n : ℕ}

def Valid (s : Screen n) : Prop := ∀ k, (s k).Valid

def Readable {α β : Type} [Reps α β] (s : α → Screen n) : Prop :=
  ∀ k, Surface.Readable fun a => s a k

variable [Forecast]

def Tuned (s : Screen n) (b : Book) : {k : Kind} → (Leg k → Line b.page) → Prop
  | .cut, L => (s .cut).Tuned b (Surface.line L)
  | .star, L => (s .star).Tuned b (Surface.line L)
  | .square, _ => True
  | .loom, L => ∀ i, (s .square).Tuned b (Surface.line fun p => L (i,p))
  | .pair, L =>
      (s .cut).Tuned b (Surface.line fun i => L (dims.glued i.1 i.2)) ∧
      ∀ i, (s .square).Tuned b (Surface.line fun p => L (i,p))

end Screen
end

/-! ## Tempest tests -/

end Voltage

set_option genInjectivity true in
/-- Larger set of variables: dilation, velocities and actual weights,
curves, and the two independent shear increments. -/
inductive Dim.Dial (d : Dim) (k : Kind)
  | tau
  | velocity (c : d.Coord k)
  | curve (i : d.Leg k) (order : ℕ) (coeff : Song.Multi)
  | shearA (i : d.Leg k)
  | shearX (i : d.Leg k)

namespace Voltage
open ZoomCalc
open scoped Matrix

variable [Request] [Design]

section

variable [Zoom] {k : Kind}

/-- The data for a Tempest test at one dilation and payment. -/
structure Strike (k : Kind) where
  x : Leg k → K
  z : Leg k → K
  weight : Leg k → K
  curve : Leg k → Song.Line K
  shearA : Leg k → K
  shearX : Leg k → K

namespace Strike

/-- Only curve orders 1 through height are used. -/
def coords (s : Strike k) (τ : K) : dims.Dial k → K
  | .tau => τ
  | .velocity c => ![s.x c.1, s.z c.1, s.weight c.1] c.2
  | .curve i r v => if 1 ≤ r ∧ r ≤ height then (s.curve i r).coeff v else 0
  | .shearA i => s.shearA i
  | .shearX i => s.shearX i

def shearS (s : Strike k) (i : Leg k) :=
  -((s.x i ^ 2 + s.z i ^ 2) / 2) * s.shearA i - s.x i * s.shearX i

end Strike
end

section
variable [Zoom]

/-- Tempest tests. Argument `z` of delta and ref is the contemporary cash digit. -/
structure Tempest (k : Kind) (n : ℕ) where
  delta : Fin n → K → MvPolynomial (dims.Dial k) K
  ref : Fin n → K → Polynomial K

namespace Tempest

variable {k : Kind} {n : ℕ}

structure Valid (s : Tempest k n) : Prop where
  delta (i z) : (s.delta i z).totalDegree ≤ cap
  ref (i z) : (s.ref i z).natDegree ≤ cap

structure Readable {α β : Type} [Reps α β] (s : α → Tempest k n) : Prop where
  delta (i v) : Lifts (fun a : α × K => ((s a.1).delta i a.2).coeff v)
  ref (i j) : Lifts (fun a : α × K => ((s a.1).ref i a.2).coeff j)

def eval (s : Tempest k n) (τ : K) (i : Fin n) (z : K) (x : Strike k) :=
  MvPolynomial.eval (x.coords τ) (s.delta i z)

/-- Reference data independent of the placements. -/
structure Seed (k : Kind) extends dims.Voice k K where
  curve : Leg k → Song.Line K
  shearA : Leg k → K
  shearX : Leg k → K

def Seed.strike (s : Seed k) : Strike k :=
  ⟨s.x, s.z, s.w .head, s.curve, s.shearA, s.shearX⟩

variable [Forecast]

structure Seed.Witness (s : Seed k) (b : Book) (g : Song.Form K) (a : K) : Prop where
  visible (i γ) : ¬ dims.Holds (dims.part i) γ → s.w γ i = 0
  momentum (γ) : s.m γ *ᵥ s.w γ = 0
  full (γ) : ∃ P : Matrix (Leg k) (dims.Row k) K,
    s.m γ * P = 1 ∧ ∀ i r, Price (-b.i 5) (P i r)
  joint : ∃ P : Matrix (Leg k) (dims.Beat k) K,
    s.chords * P = 1 ∧ ∀ i r, Price (-b.i 5) (P i r)
  degree (i) {r} : 1 ≤ r → r ≤ height → (s.curve i r).totalDegree ≤ Song.cap r
  null (i) {r} : r ≤ height → Song.eik g (s.x i) (s.z i) (s.curve i) r = 0
  payment (γ e) {r} : 1 ≤ r → r ≤ height →
    dims.bill (fun i => s.w γ i • s.curve i r) e = 0
  axial (e) : dims.bill s.shearA e = a
  across (e) : dims.bill s.shearX e = 0
  along (e) : dims.bill s.strike.shearS e = 0
  price_x (i) : Price (-b.i 5) (s.x i)
  price_z (i) : Price (-b.i 5) (s.z i)
  price_w (γ i) : Price (-b.i 5) (s.w γ i)
  price_curve (i) {r} : 1 ≤ r → r ≤ height → ∀ v, Price (-b.i 5) ((s.curve i r).coeff v)
  price_A (i) : Price (-b.i 5) (s.shearA i)
  price_X (i) : Price (-b.i 5) (s.shearX i)

/-- Transmission-capable assignment. The foil digits can vary even off-grid. -/
structure RequestOK (b : Book) (d : Date b.page) (x : Chit b.page K) : Prop where
  head : x (d, .head) = 1
  size (j) : Price (-b.i 4) (x j)
  int (j) : tagAt d j = none → IntK (x j)

/-- Evaluation on the lines. Contraction with x uses all digits; the hidden
entries of the line fields used here will be zero. -/
def actual (b : Book) (d : Date b.page) (L : Leg k → Line b.page)
    (x : Chit b.page K) : Strike k where
  x i := (L i).vX
  z i := (L i).vZ
  weight i := b.boost d * (x ⬝ᵥ (L i).level)
  curve i := (L i).curve
  shearA i := x ⬝ᵥ (L i).shearA
  shearX i := x ⬝ᵥ (L i).shearX

def test (s : Tempest k n) (b : Book) (τ : K) (d : Date b.page)
    (L : Leg k → Line b.page) (i : Fin n) (x : Chit b.page K) :=
  s.eval τ i (x (d, .cash)) (actual b d L x)

/-- Guarantees for placement at the chosen dilation.
`cash` is the U shear payment for one cash digit. -/
structure Stable (s : Tempest k n) (b : Book) (τ : K) (d : Date b.page)
    (L : Leg k → Line b.page) (g : Song.Form K) (cash : K) : Prop where
  bolt (i x) : RequestOK b d x →
    ∀ q : Seed k, q.Witness b g (cash * x (d, .cash)) →
    ∀ t, Low t (s.eval τ i (x (d, .cash)) q.strike) →
      Low (t + b.i 35) (s.test b τ d L i x)
  shift (i x x') : RequestOK b d x → RequestOK b d x' →
    (∀ j, tagAt d j = none → x j = x' j) →
    ∃ a, Price (b.i 11) a ∧ s.test b τ d L i x' = (1+a) * s.test b τ d L i x

/-- Guarantee for choosing the dilation. No need for liftable witnesses.
Only the scalar reference polynomials have to be liftable with the tests. -/
def Lit (s : Tempest k n) (b : Book) (τ : K) : Prop :=
  ∀ (i : Fin n) (z : K), IntK z → Price (-b.i 4) z →
    (∀ j, Price (-(0.01*b.d)) ((s.ref i z).coeff j)) →
    ∀ j, Low (0.01*b.d) ((s.ref i z).coeff j) →
      Low ((5*(j : ℝ)+0.2) * b.d) ((s.ref i z).eval τ)

end Tempest

/-- Tempest test pools on a loom or on any of the fillers in a pair. -/
structure Storm (n : ℕ) where
  loom : Tempest .loom n
  square : Tempest .square n

namespace Storm

variable {n : ℕ}

def Valid (s : Storm n) := s.loom.Valid ∧ s.square.Valid

def Readable {α β : Type} [Reps α β] (s : α → Storm n) :=
  Tempest.Readable (fun a => (s a).loom) ∧ Tempest.Readable (fun a => (s a).square)

variable [Forecast]

def Lit (s : Storm n) (b : Book) (τ : K) := s.loom.Lit b τ ∧ s.square.Lit b τ

def Stable (s : Storm n) (b : Book) (τ : K) (d : Date b.page) :
    {k : Kind} → (Leg k → Line b.page) → Song.Form K → K → Prop
  | .loom, L => s.loom.Stable b τ d L
  | .pair, L => fun g cash => ∀ i, s.square.Stable b τ d (fun p => L (i,p)) g cash
  | _, _ => fun _ _ => True

end Storm
end

end Voltage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place
