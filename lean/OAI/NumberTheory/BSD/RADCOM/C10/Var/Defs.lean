module

public import OAI.NumberTheory.BSD.RADCOM.C10.Var.Div
public import OAI.NumberTheory.BSD.RADCOM.Pressure.Defs
public import OAI.NumberTheory.BSD.RADCOM.HMat.Defs
public import OAI.NumberTheory.BSD.RADCOM.QMat.Analysis

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C10
open OAI.NumberTheory.HeckeWeil.AR

variable {D : Type} {L N I J : Type*}

namespace DualVar

/-- The open region for the variational inequality. -/
def region (a total : ℝ) : Set (QCol D × ℝ) :=
  {p | a * ‖p.1‖ ^ 2 < p.2 ∧ p.2 < total - a * ‖p.1‖ ^ 2}

/-- Allowed differentiation direction. -/
def dir (a : ℝ) (Y : HMat D) (x : QCol D) : QCol D × ℝ :=
  (Y.mat * x, -a * Y.quad x)

/-- Move penalty of size `mass` from `lo` to `hi`, on top of
`rest` penalty weights. -/
structure Move (N : Type*) where
  lo : N
  hi : N
  mass : ℝ
  rest : N → ℝ

def Move.state [DecidableEq N] (m : Move N) (n : N) : N → ℝ :=
  m.rest + Pi.single n m.mass

structure Move.Ok [LE N] (m : Move N) : Prop where
  le : m.lo ≤ m.hi
  pos : 0 < m.mass
  nonneg : ∀ n, 0 ≤ m.rest n

/-- Abstract path via the telescoping law. -/
structure Path [Fintype I] [LinearOrder N] [OrderBot N] [OrderTop N]
    (moves : I → Move N) (total : ℝ) : Prop where
  pos : 0 < total
  ok : ∀ i, (moves i).Ok
  telescope (f : (N → ℝ) → ℝ) :
    ∑ i, (f ((moves i).state (moves i).hi) - f ((moves i).state (moves i).lo)) =
      f (Pi.single ⊤ total) - f (Pi.single ⊥ total)

structure Label [Preorder L] [Preorder N] [OrderBot N] [OrderTop N]
    (B : N → L) (V : Deg L ℝ) (bottom top : L) : Prop where
  reg : ∀ n, V.Reg (B n)
  mono : Monotone B
  bot : B ⊥ = bottom
  top_eq : B ⊤ = top

/-- Strike/charge/direction choices for each move. Charges may use **any** regular
targets; the pressure change is evaluated at their grading within the move. -/
structure Offer (D : Type) (L J : Type*) where
  rate : ℝ
  pen : Pens J L
  twist : QCol D

structure Offer.Ok (o : Offer D L J) (V : Deg L ℝ) : Prop where
  nonneg : o.pen.Nonneg
  reg : ∀ j, V.Reg (o.pen.tgt j)

def Move.clamp [Lattice L] (m : Move N) (B : N → L) (S : L) : L :=
  B m.lo ⊔ (B m.hi ⊓ S)

def Move.pen (m : Move N) (B : N → L) (S : L) : Pens (N ⊕ Unit) L :=
  Pens.push ⟨m.rest, B⟩ m.mass S

variable [Lattice L] [Len L] [Fintype N] [Fintype J]

/-- Change Δ at any target. -/
def deltaAt (h : QCol D → Deg L ℝ) (B : N → L) (m : Move N)
    (S : L) (p : QCol D × ℝ) : ℝ :=
  (h p.1).P (m.pen B S) p.2 - (h p.1).P (m.pen B (B m.lo)) p.2

def delta (h : QCol D → Deg L ℝ) (B : N → L) (m : Move N)
    (p : QCol D × ℝ) : ℝ :=
  deltaAt h B m (B m.hi) p

def cost (V : Deg L ℝ) (B : N → L) (m : Move N) (o : Offer D L J) : ℝ :=
  m.mass * (V.P o.pen o.rate - V.pObj o.pen o.rate (B m.lo))

def gain (h : QCol D → Deg L ℝ) (B : N → L) (m : Move N) (o : Offer D L J)
    (p : QCol D × ℝ) : ℝ :=
  o.rate * delta h B m p -
    ∑ j, o.pen.w j * (delta h B m p - deltaAt h B m (m.clamp B (o.pen.tgt j)) p)

end DualVar

open DualVar

/-- Dual variational inequality with correction `e`, over vertical `v` and
horizontal `h` degrees already restricted to the interval for this problem.
It says, distributionally in (`x`,width),

`e x Y + ∑ (gain + D_dir delta) ≤ ∑ cost`.

The cost here needn't localize the vertical pressure to each move interval. -/
def DualVar [Lattice L] [Len L] (a : ℝ) (e : QCol D → HMat D → ℝ)
    (v : HMat D → Deg L ℝ) (h : QCol D → Deg L ℝ) (bottom top : L) : Prop :=
  ∀ {Y : HMat D}, 0 ≤ Y →
  ∀ {N I J : Type} [Fintype N] [Fintype I] [Fintype J]
    [LinearOrder N] [OrderBot N] [OrderTop N] [Nontrivial N]
    {total : ℝ} {m : I → Move N} {B : N → L} {o : I → Offer D L J},
  Path m total → Label B (v Y) bottom top → (∀ i, (o i).Ok (v Y)) →
    DivBound (region a total)
      (fun p => ∑ i, delta h B (m i) p • dir a Y (o i).twist)
      (fun p => (∑ i, (cost (v Y) B (m i) (o i) - gain h B (m i) (o i) p)) - e p.1 Y)

end OAI.NumberTheory.BSD.RADCOM.C10
