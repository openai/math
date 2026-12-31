module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Binomial.Equation
public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stencil
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Source

/-!
# Script compiler

A stage supplies direct stencils and raw marker actors in the same
ring. Compilation produces a formal Laurent realization out of the
stencils and the binomial formulas for powers of marker actors.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Compiler

open Binomial MPoly Spec

variable {ι T σ R : Type} {n : ℕ}

inductive Axis (μ : Type) where
  | main
  | marker (i : μ)
  | silent

/-- Unpacking shifts [0,h] (arithmetic) and [0,w] (markers). -/
def envelope {μ : Type} (read : ι → Axis μ) (h : ℝ) (w : μ → ℝ) : Box ι :=
  fun i =>
    match read i with
    | .main => (h, 0)
    | .marker j => (w j, 0)
    | .silent => 0

/-- Marker copies (typically one per arithmetic axis).
A layout does not depend on the mesh. -/
structure Layout (ι T σ : Type) (n : ℕ) where
  read : σ → ι → Axis (Fin n)
  contact : σ → Contact T

namespace Layout

variable (p : Layout ι T σ n)

/-- Direct letters: everything except in-scope binomials. -/
def Direct (t : T) : Prop :=
  ∀ k : σ, ∀ l : Letter, l.support ≤ n → (p.contact k).letter l ≠ t

structure Valid (B : T → Box ι) : Prop where
  unique : ∀ k k' l l',
    (p.contact k).letter l = (p.contact k').letter l' → k = k' ∧ l = l'
  fee : ∀ k, ∀ l : Letter, l.support ≤ n →
    envelope (p.read k) l.fee.1 (fun i => l.fee.2 i) ≤ B ((p.contact k).letter l)
  scalar : ∀ k, ∀ a : K, IsIntegral ℤ a → a ≠ 0 → ∀ r : ℚ, 0 ≤ r →
    p.Direct ((p.contact k).scalar a r) ∧
    B ((p.contact k).scalar a r) ≤
      envelope (p.read k) (r * h (MvPolynomial.C a : Film)) 0
  marker : ∀ k, ∀ i : Fin n, ∀ r : ℚ, 0 ≤ r →
    p.Direct ((p.contact k).marker i r) ∧
    B ((p.contact k).marker i r) ≤
      envelope (p.read k) 0 (fun j => if j = i then (r : ℝ) else 0)

/-- Stage actors. Equations involving binomials are the prescribed ones.
Shift/box convention throughout in the upper, minus-lower order. -/
structure Stage [CommRing R] (shift : R → Box ι → Prop) (s : T → Stencil ι R)
    (B : T → Box ι) (E : Set (Word T)) (N : ℕ) (D : ℝ) : Prop where
  laws : Laws shift
  fits : ∀ t, p.Direct t → (s t).Fits shift N D (B t)
  narrow : ∀ t, p.Direct t → (s t).Narrow
  scalar : ∀ k, ∀ a : K, IsIntegral ℤ a → a ≠ 0 → ∀ r : ℚ, 0 ≤ r →
    (s ((p.contact k).scalar a r)).Thin
  marker : ∀ k, ∀ i : Fin n, ∀ r : ℚ, 0 ≤ r →
    (s ((p.contact k).marker i r)).Thin
  ink : ∀ k, ∃ ink : Ink (Fin n) R, ink.Raw ∧
    (∀ x h w, ink.ok x h w → shift x (envelope (p.read k) h w)) ∧
    ink.Anchored (fun a r => (s ((p.contact k).scalar a r)).total)
      (fun i r => (s ((p.contact k).marker i r)).total)
  check : ∀ q ∈ E,
    ((∀ t ∈ q.vars, p.Direct t) ∧ Checked s q) ∨
    ∃ k, (p.contact k).Eqn n q

end Layout

/-- Actors represented on the mesh. -/
def Mesh [Ring R] (Good : (A : Type) → [Ring A] → Prop)
    (shift : R → Box ι → Prop) (N : ℕ) : Prop :=
  ∃ (move : (ι → ℤ) → R),
    move 0 = 1 ∧ (∀ z z', move (z+z') = move z * move z') ∧
    (∀ z, shift (move z) (post N z)) ∧
    ∃ (A : Type) (_ : Ring A), Good A ∧
      ∃ φ : R →+* AddMonoidAlgebra A (ι → ℤ),
        (∀ z, φ (move z) = AddMonoidAlgebra.single z 1) ∧
        (∀ x b, shift x b → ∀ z ∈ (φ x).coeff.support, post N z ≤ b + pad (1/N))

def CompilerAPI : Prop :=
  ∀ {ι T σ : Type} [Fintype ι] [Nonempty ι]
    {Good : (A : Type) → [Ring A] → Prop}
    {B : T → Box ι} {E : Set (Word T)}
    {n : ℕ} {p : Layout ι T σ n} {D : ℝ},
  p.Valid B →
  0 ≤ D →
  (∀ N : ℕ, 0 < N →
    ∃ (R : Type) (_ : CommRing R)
      (shift : R → Box ι → Prop) (s : T → Stencil ι R),
      p.Stage shift s B E N D ∧ Mesh Good shift N) →
  Realizable Good B E

end OAI.NumberTheory.Langlands.BlochKato.TP.Compiler
