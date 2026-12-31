module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry.Coach
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry.Plan

/-! # Ticket for arithmetic stencils -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry
open Spike ED Poles ArithmeticGeometry.Langlands.Script Compiler
open scoped Scalar

variable {P V : Type} [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]
  {n : ℕ}

def Token.cab {P V : Type} : Token P V → Prop
  | .scalar .. | .move .. | .eval .. | .tag .. | .correction .. => True
  | _ => False

theorem Token.y_cab {P V : Type} (t : Token P V) : t.cab → t.y := by
  cases t <;> simp [Token.cab, Token.y]

section
variable (h : V → ℝ)

def fare (n : ℕ) (t : Token P V) : Box (Fin n) := fun i => fee h n t (.inl i)

theorem fare_zero {t : Token P V} (ht : charge h t = 0) :
    fare h n t = 0 := by
  unfold fare; rw [fee_of_zero _ ht]; rfl

theorem fare_axial {t : Token P V} {i : Fin n} {p} (ht : charge h t = Pad.poi i p) :
    fare h n t = axial i (cover p) := by
  unfold fare; rw [fee_of_poi _ ht]
  funext j
  rcases eq_or_ne j i with rfl | hj
  · simp
  · simp [hj]

theorem fare_pair {t : Token P V} {e : Bool ↪ Fin n} {q}
    (ht : charge h t = doublet (up e) q) :
    fare h n t = flat e q := by
  unfold fare; rw [fee_of_doublet _ ht]; rfl
end

variable {C : Ac.{0}} [Abel C] [Scalar C] [Division] [TorsionData]
  [AddCommGroup V] {b : Board C (Fin n) P V} {D : Desk b}
  {s : Setup P V} {m : Motor D s.h n}

structure Ticket (s : Setup P V) (D : Desk b) (d : Ruler)
    (t : Token P V) (u : Stencil (Fin n) D.R) : Prop where
  hem : D.Hem d (fare s.h n t) u
  narrow : u.Narrow
  thin : t.cab → u.Thin

def readCoach (r : Token P V → Stencil (Fin n) D.R)
    (e : Bool ↪ Fin n) (c : Champ P V) : Coach D c where
  x j := r (.x (up e) c j)
  z i := r (.z (up e) c i)
  inv := r (.inv (up e) c)

/-- Kit and coach behavior on the token assignment. -/
structure Trip (s : Setup P V) (m : Motor D s.h n) (d : Ruler)
    (r : Token P V → Stencil (Fin n) D.R) : Prop where
  ticket (t) : Ticket s D d t (r t)
  scalar (x) : (r (.scalar x)).total = algebraMap K0 D.R x
  move (i : ℕ) (hi : i < n) (p) :
    (r (.move i p)).total = (m.mv ⟨i,hi⟩).t p
  correction (i : ℕ) (hi : i < n) (p q) :
    (r (.correction i p q)).total = (m.mv ⟨i,hi⟩).correction p q
  eval (i : ℕ) (hi : i < n) (v w f) :
    (r (.eval i v w f)).total = (m.ev ⟨i,hi⟩).eval v w f
  tag (i : ℕ) (hi : i < n) (p v w f) :
    (r (.tag i p v w f)).total = m.tag ⟨i,hi⟩ p v w f
  coach (e c) : s.Triggered (up e) c → Carries m e d c (readCoach r e c)

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry
