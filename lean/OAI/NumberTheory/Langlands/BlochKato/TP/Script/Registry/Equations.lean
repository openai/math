module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry.Token
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Script
public import OAI.NumberTheory.Langlands.BlochKato.TP.Binomial.Equation
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Environment

/-! # Equations for the global script -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry

open Spike Pad ED Poles Spec
open scoped ArithmeticGeometry.Langlands.Script.Scalar

/-- Input for naming letters and equations. -/
structure Setup (P V : Type) [AddCommGroup P] [Lattice P] where
  env : Environment P V
  h : V → ℝ
  principal : MPoly.K → P

variable {P V : Type}

/-- Summing syntax over a finite type via choice of order. -/
def listOf {ι α : Type} [Fintype ι] (f : ι → α) : List α :=
  Finset.univ.toList.map f

abbrev Doc (P V : Type) := Word (Token P V)

open Word

def sniffWord {ι : Type} [Fintype ι]
    (i : ℕ) (v w z : V) (d e f : ℚ)
    (a b c : ι → Torsion.P → K0) : Doc P V :=
  termsSum (listOf fun j =>
    mul (mul (atom (.eval i v d (a j))) (atom (.eval i w e (b j))))
        (atom (.eval i z f (c j))))

section Driver
variable [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]
  [Division] [TorsionData] [AddCommGroup V]

/-- Equations on field, translation and evaluation letters. -/
inductive DriverEq : Doc P V → Prop
  | one : DriverEq (diff (atom (.scalar 1)) (int 1))
  | add (x y) : DriverEq (diff (atom (.scalar (x + y)))
      (add (atom (.scalar x)) (atom (.scalar y))))
  | mul (x y) : DriverEq (diff (atom (.scalar (x * y)))
      (mul (atom (.scalar x)) (atom (.scalar y))))
  | identity (i) : DriverEq (diff (atom (.move i 0)) (int 1))
  | offset (i p) : DriverEq (diff (atom (.move i (offset p))) (atom (.move i p)))
  | inverse (i p) : DriverEq (diff (mul (atom (.move i p)) (atom (.move i (-p)))) (int 1))
  | correction (i p q) : DriverEq (diff
      (mul (atom (.move i p)) (atom (.move i q)))
      (mul (atom (.move i (p+q))) (atom (.correction i p q))))
  | tag (i p v d f) : DriverEq (diff (atom (.tag i p v d f))
      (mul (atom (.move i p)) (atom (.eval i v d f))))
  | eval_add (i v d f g) : DriverEq (diff (atom (.eval i v d (f + g)))
      (add (atom (.eval i v d f)) (atom (.eval i v d g))))
  | eval_smul (i v d f x) : DriverEq (diff (atom (.eval i v d (x • f)))
      (mul (atom (.scalar x)) (atom (.eval i v d f))))
  | eval_zero (i d f) : DriverEq (diff (atom (.eval i 0 d f)) (atom (.scalar (f 0))))
  | eval_one (i v) : DriverEq (diff (atom (.eval i v 0 1)) (int 1))
  | eval_mul (i v) {d e f g} (hf : f ∈ Torsion.unary d) (hg : g ∈ Torsion.unary e) :
      DriverEq (diff (atom (.eval i v (d + e) (f * g)))
        (mul (atom (.eval i v d f)) (atom (.eval i v e g))))
  | sniff (i v w) {ι : Type} [Fintype ι] [Nonempty ι]
      {d e f} {a b c : ι → Torsion.P → K0}
      (ha : ∀ j, a j ∈ Torsion.unary d) (hb : ∀ j, b j ∈ Torsion.unary e)
      (hc : ∀ j, c j ∈ Torsion.unary f)
      (hm : ∀ s t, ∑ j, a j s * b j t * c j (s + t) = 0) :
      DriverEq (sniffWord i v w (v + w) d e f a b c)

end Driver

/-- Translation (scalar case) or translation times theta (column case). -/
def driver [Division] [TorsionData] (i : ℕ) (p : P) :
    (col : Option (Lens V)) → Block.Coord col → Token P V
  | none, _ => .move i p
  | some l, j => .tag i p l.v l.width (l.theta j)

def drive [Division] [TorsionData] (e : Bool ↪ ℕ) (b : Block P V) :
    b.Index → Token P V :=
  driver (e b.axis) b.p b.col

/-- Equations on the letters for a prescription. -/
inductive ChampEq [Division] [TorsionData] (e : Bool ↪ ℕ) (c : Champ P V) : Doc P V → Prop
  | inverse : ChampEq e c (diff
      (mul (atom (.x e c c.sel)) (atom (.inv e c))) (int 1))
  | linear (i : Fin c.m) : ChampEq e c (bilinear (listOf
      (fun j : c.Index => (.scalar (c.eqn i j), .x e c j))))
  | block (b : Fin c.n) (j : (c.block b).Index) : ChampEq e c (bilinear
      [(drive e (c.block b) j, .z e c b), (.scalar (-1), .x e c ⟨b,j⟩)])

variable [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]
  [Division] [TorsionData] [AddCommGroup V]

namespace Setup

variable (s : Setup P V)

def Triggered (e : Bool ↪ ℕ) (c : Champ P V) : Prop :=
  c.Triggered (s.env.pair e).grid.wire (s.env.pair e).lineAt

def contact (i : ℕ) : Binomial.Contact (Token P V) where
  letter := Token.ink i
  scalar a r := .move i ((r : ℝ) • s.principal a)
  marker j r := .marker i j r

/-- All required equations. -/
inductive Eqn : Doc P V → Prop
  | driver {q} (h : DriverEq q) : Eqn q
  | champ {e c q} (h : s.Triggered e c) (q' : ChampEq e c q) : Eqn q
  | marker (i j r) : Eqn (diff
      (mul (atom (.marker i j r)) (atom (.marker i j (-r)))) (int 1))
  | binomial {i n q} (h : (s.contact i).Eqn n q) : Eqn q

/-- The global script. -/
def script : Pad.Script P where
  T := Token P V
  charge := charge s.h
  level := Token.level
  eqn := s.Eqn

/-- Stage equations. The synonym helps with type inference, e.g. dot notation. -/
def eqnAt (n : ℕ) : Set (Doc P V) := s.script.eqnAt n

theorem mem_eqnAt (n : ℕ) (q : Doc P V) :
    q ∈ s.eqnAt n ↔ s.Eqn q ∧ ∀ t ∈ q.vars, t.level ≤ n := .rfl

end Setup
