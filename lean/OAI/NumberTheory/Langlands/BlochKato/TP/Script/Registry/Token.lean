module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spike.Champ
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Display
public import OAI.NumberTheory.Langlands.BlochKato.TP.Binomial.Letter

/-!
# Registry of script letters

This is one fixed global alphabet. At a finite stage the axes and marker
indices in use are bounded by the stage number; only equations whose letters
fit within these bounds are needed. For convenience we incrementally allow
denominators of rational degrees as well.

Only `move` has a non-box charge. It is essential that `move` is a
driver letter (and not itself assigned a complicated prescription).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry

open Spike Pad ED Poles

inductive Token (P V : Type)
  | scalar (x : K0)
  /-- Projective translation by a width-zero pole, with argument automatically
  reduced by `offset`. -/
  | move (i : ℕ) (p : P)
  | correction (i : ℕ) (p q : P)
  | eval (i : ℕ) (v : V) (d : ℚ) (f : Torsion.P → K0)
  /-- Auxiliary product of translation and evaluation. -/
  | tag (i : ℕ) (p : P) (v : V) (d : ℚ) (f : Torsion.P → K0)
  /-- Spike prescription entry. -/
  | x (e : Bool ↪ ℕ) (c : Champ P V) (k : c.Index)
  /-- Inverse of designated entry. -/
  | inv (e : Bool ↪ ℕ) (c : Champ P V)
  /-- Block after removing translation and theta. -/
  | z (e : Bool ↪ ℕ) (c : Champ P V) (b : Fin c.n)
  | marker (i j : ℕ) (r : ℝ)
  | ink (i : ℕ) (l : Binomial.Letter)

variable {P V : Type}

def bound (e : Bool ↪ ℕ) : ℕ := max (e false + 1) (e true + 1)

theorem bound_le (e : Bool ↪ ℕ) (n : ℕ) : bound e ≤ n ↔ ∀ i, e i < n := by
  simp [bound]

def Token.level : Token P V → ℕ
  | .scalar .. => 0
  | .move i _ | .correction i .. => i + 1
  | .eval i _ d _ | .tag i _ _ d _ => max (i + 1) d.den
  | .x e .. | .inv e .. | .z e .. => bound e
  | .marker i j _ => max (i + 1) (j + 1)
  | .ink i l => max (i + 1) l.support

variable [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]

/-- Inject a pair of box costs. -/
def doublet (e : Bool ↪ ℕ) (q : Bool → ℝ × ℝ) : Cost P :=
  ∑ i, poi (e i) (box (q i))

def xFee (b : Block P V) (i : Bool) : ℝ × ℝ := cover (b.pole i)

def invFee (c : Champ P V) (i : Bool) : ℝ × ℝ := (-c.t i, c.t i)

def tax (h : V → ℝ) : Option (Lens V) → ℝ
  | none => 0
  | some l => l.cost h

def zFee (h : V → ℝ) (b : Block P V) (i : Bool) : ℝ × ℝ :=
  if i = b.axis then (width b.p - tax h b.col, 0) else b.box

/-- Arithmetic plus marker fee for binomial letters. -/
def inkFee (i : ℕ) (c : ℝ) (w : ℕ →₀ ℝ) : Cost P :=
  poi i (strip c) + w.sum (fun j r => mark P (i,j) (r,0))

def charge (h : V → ℝ) : Token P V → Cost P
  | .scalar .. | .correction .. => 0
  | .move i p => poi i (offset p)
  | .eval i v d _ => poi i (strip (d * h v))
  | .tag i p v d _ => poi i (box (cover (offset p) + (d * h v, 0)))
  | .x e c k => doublet e (xFee (c.block k.1))
  | .inv e c => doublet e (invFee c)
  | .z e c b => doublet e (zFee h (c.block b))
  | .marker i j r => mark P (i,j) (r,-r)
  | .ink i l => inkFee i l.fee.1 l.fee.2

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry
