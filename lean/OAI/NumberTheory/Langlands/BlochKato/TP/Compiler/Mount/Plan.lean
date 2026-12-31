module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.API

/-!
# Layout for combining arithmetic stencils and marker actors

Three kinds of letters may be used at each stage:
* Y: compiled via arithmetic stencils
* mark: translations on a single marker axis
* binomial (may refer to previous two via contact equations)

Other letters can be ignored at this stage.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Mount

open Binomial MPoly Spec

abbrev Axes (n : ℕ) := Fin n ⊕ (Fin n × Fin n)

variable {n : ℕ}

/-- One marker copy per arithmetic axis. -/
def read (i : Fin n) : Axes n → Axis (Fin n)
  | .inl j => if j = i then .main else .silent
  | .inr (j,k) => if j = i then .marker k else .silent

/-- Single marker translation. -/
def spot (i j : Fin n) (r : ℝ) : Box (Axes n) :=
  point (Pi.single (.inr (i,j)) r)

structure Plan (n : ℕ) (T : Type) where
  contact : Fin n → Contact T
  Y : T → Prop
  mark : Fin n → Fin n → ℝ → T

variable {T R : Type}

namespace Plan

variable (p : Plan n T)

def layout : Layout (Axes n) T (Fin n) n :=
  ⟨read,p.contact⟩

structure Valid (B : T → Box (Axes n)) : Prop where
  layout : p.layout.Valid B
  y : ∀ t, p.Y t → p.layout.Direct t ∧ ∀ ij, 0 ≤ B t (.inr ij)
  mark : ∀ i j r, ¬p.Y (p.mark i j r) ∧ p.layout.Direct (p.mark i j r) ∧
    spot i j r ≤ B (p.mark i j r)
  unique : ∀ i j r i' j' r', p.mark i j r = p.mark i' j' r' → i = i' ∧ j = j' ∧ r = r'
  scalar : ∀ i, ∀ a : K, IsIntegral ℤ a → a ≠ 0 → ∀ r : ℚ, 0 ≤ r →
    p.Y ((p.contact i).scalar a r)
  marker : ∀ i j : Fin n, ∀ r : ℚ, 0 ≤ r →
    (p.contact i).marker j r = p.mark i j r

def inverse (i j : Fin n) (r : ℝ) : Word T :=
  .diff (.mul (.atom (p.mark i j r)) (.atom (p.mark i j (-r)))) (.int 1)

/-- Stencil part of input. -/
structure Arithmetic [Ring R]
    (shift : R → Box (Fin n) → Prop)
    (s : T → Stencil (Fin n) R)
    (B : T → Box (Axes n)) (E : Set (Word T)) (N : ℕ) (D : ℝ) : Prop where
  fits : ∀ t, p.Y t → (s t).Fits shift N D (fun i => B t (.inl i))
  narrow : ∀ t, p.Y t → (s t).Narrow
  scalar : ∀ i, ∀ a : K, IsIntegral ℤ a → a ≠ 0 → ∀ r : ℚ, 0 ≤ r →
    (s ((p.contact i).scalar a r)).Thin
  check : ∀ q ∈ E,
    ((∀ t ∈ q.vars, p.Y t) ∧ Checked s q) ∨
    (∃ i j r, q = p.inverse i j r) ∨
    (∃ i, (p.contact i).Eqn n q)

end Plan

end OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Mount
