module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World

/-!
# Positive diagrams: syntax

Only two primitive kinds of predicates needed: component-wise liveness on fixed times
and robust price bounds.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet.Positive

open Oscillator Filter
open scoped NNRat
open MvPolynomial (aeval)
variable {p : ℕ} [Fact p.Prime] {N L : Type} [Finite L] {I J : Type}
variable {Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} [∀ n, Finite (Ls n)]

/-- Polynomial expressions. -/
abbrev Term (I : Type) := MvPolynomial I ℤ

/-- Choice of resource to add to stock, given one signal input. -/
inductive Resource (N : Type) where
| step (x : Book N) (b : ℝ) (q : ℚ≥0)
| full (x : Book N) (b : ℝ)

/-- Component-wise atom. -/
inductive Kind (N : Type) where
| live (times : Set ℝ)
| charge (A : Resource N) (b : ℝ)

structure Atom (N I : Type) where
  kind : Kind N
  term : Term I

def Atom.relabel (f : I → J) (A : Atom N I) : Atom N J where
  kind := A.kind
  term := MvPolynomial.rename f A.term

/-- A countable positive diagram. Free parameters indexed by I (in our theorem, finite). -/
structure Code (N I : Type) where
  J : Type
  [countable_vars : Countable J]
  H : Type
  [countable_checks : Countable H]
  check : H → Atom N (I ⊕ J)

attribute [instance] Code.countable_vars Code.countable_checks

def Resource.basket (A : Resource N) (c : LocalScene p N) (Z : Signal p L) :
    Set (Offer c.s p N L) :=
  match A with
  | .step x b q => { Offer.step c.frame x Z b q }
  | .full x b => Vertical.full c.frame x Z b

def Kind.Test (B : Kind N) (c : LocalScene p N) (P : Probe c.D.data L)
    (K : Kit c.s p N L) (Z : Signal p L) : Prop :=
  match B with
  | .live times => ∀ t ∈ times, K.Live t Z
  | .charge A b => Charge c P K (A.basket c Z) b

variable {D : Stage p N κ}

def Kind.Holds (B : Kind N) (w : World D) (X : Raw p Ls) : Prop :=
  ∀ᶠ n in D.U, B.Test (D.c n) (D.bg n) (w.k n) (X n)

def Atom.Holds (A : Atom N I) (w : World D) (X : I → Raw p Ls) : Prop :=
  A.kind.Holds w (aeval X A.term)

@[simp] lemma Atom.holds_relabel (f : I → J) (A : Atom N I) (w : World D) (X : J → Raw p Ls) :
    (A.relabel f).Holds w X ↔ A.Holds w (X ∘ f) := by
  simp only [Holds,relabel,MvPolynomial.aeval_rename]


def Code.Holds (F : Code N I) (w : World D) (X : I → Raw p Ls) : Prop :=
  ∃ Y : F.J → Raw p Ls, ∀ h, (F.check h).Holds w (Sum.elim X Y)

def Code.Poss (F : Code N I) (w : World D) (X : I → Raw p Ls) : Prop :=
  ∃ v, w.Free v ∧ F.Holds v X

/-- Total interpretations to cover. -/
structure Case (p : ℕ) [Fact p.Prime] (N : Type) where
  L : Type
  [finite : Finite L]
  Ω : Type
  Ls : Ω → Type
  κ : Casting Ls L
  [sets : ∀ n, Finite (Ls n)]
  D : Stage p N κ
  w : World D

attribute [instance] Case.finite Case.sets

abbrev Goal (p : ℕ) [Fact p.Prime] (N I : Type) :=
  ∀ c : Case p N, (I → Raw p c.Ls) → Prop

/-- A predicate has a uniform positive definition. -/
def Definable (p : ℕ) [Fact p.Prime] (N I : Type) (P : Goal p N I) : Prop :=
  ∃ F : Code N I, ∀ (c : Case p N) X, F.Holds c.w X ↔ P c X

end Parapet.Positive

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
