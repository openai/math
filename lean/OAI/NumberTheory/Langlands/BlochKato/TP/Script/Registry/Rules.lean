module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry.Equations

/-!
# Usable equations at a finite or infinite stage

The rules suffice already at a finite stage, even before upgrading box costs
to pole costs. Actors are named by their tokens.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry

open Spike ED Poles

variable {P V R : Type} [CommRing R]

/-- Value of the theta actor for an entry of a column. -/
def theta [Division] [TorsionData] (r : Token P V → R) (i : ℕ) (l : Lens V) (j : l.Index) : R :=
  r (.eval i l.v l.width (l.theta j))

variable [Division] [TorsionData]

def factor (r : Token P V → R) (i : ℕ) : (col : Option (Lens V)) → Block.Coord col → R
  | none, _ => 1
  | some l, j => theta r i l j

/-- Actor-valued solution for a prescription. -/
structure Solved [Algebra K0 R] (r : Token P V → R) (e : Bool ↪ ℕ) (c : Champ P V) : Prop where
  inv : r (.x e c c.sel) * r (.inv e c) = 1
  eqn (b) : ∑ j, c.eqn b j • r (.x e c j) = 0
  block (b : Fin c.n) (j : (c.block b).Index) :
    r (.x e c ⟨b,j⟩) = r (.move (e (c.block b).axis) (c.block b).p) *
      factor r (e (c.block b).axis) (c.block b).col j * r (.z e c b)

variable [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]

/-- Rules guaranteed for use at axes in I. -/
structure Rules (s : Setup P V) (I : Set ℕ) [Algebra K0 R] (r : Token P V → R) : Prop where
  scalar (x : K0) : r (.scalar x) = algebraMap K0 R x
  move_zero {i : ℕ} (hi : i ∈ I) : r (.move i 0) = 1
  move_offset {i : ℕ} (hi : i ∈ I) (p) : r (.move i (offset p)) = r (.move i p)
  move_inv {i : ℕ} (hi : i ∈ I) (p) : r (.move i p) * r (.move i (-p)) = 1
  correction {i : ℕ} (hi : i ∈ I) (p q) :
    r (.move i p) * r (.move i q) = r (.move i (p+q)) * r (.correction i p q)
  marker_inv {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) (x) :
    r (.marker i j x) * r (.marker i j (-x)) = 1
  solve {e c} (he : ∀ b, e b ∈ I) (hc : s.Triggered e c) : Solved r e c

/-- Joint injectivity certificate: the canonical pair in each lens column
generates the unit ideal. -/
def Rows (I : Set ℕ) (r : Token P V → R) : Prop :=
  ∀ i ∈ I, ∀ l : Lens V, l.Valid →
    ∃ a : Bool → R, ∑ j, theta r i l (.inl j) * a j = 1
