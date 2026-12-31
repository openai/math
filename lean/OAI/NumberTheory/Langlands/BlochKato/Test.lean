module

public import OAI.NumberTheory.Langlands.BlochKato.Interaction
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Sum

/-!
# Ordinary reference lists

Paper 9 SW-R2 augmentation terms, grouped into a finite list (`Test`).
The local geometries and interactions can vary in the list. Intended
for a cone `G`. The list/context doesn't include the references themselves.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab

variable {K : LabelKit} {G : Geo K} {A B : Lab K}

/-- A finite list of weighted interactions. -/
structure Test (G : Geo K) where
  ι : Type
  [inst : Fintype ι]
  H : ι → Geo K
  J : ∀ i : ι, Interaction G (H i)
  w : ι → ℝ

attribute [instance] Test.inst

namespace Test

/-- Interaction laws, nonnegative weights. Admissibility (concavity
of an augmented degree) is a separate property. -/
structure Law (T : Test G) : Prop where
  law : ∀ i, (T.J i).Law
  nonneg : ∀ i, 0 ≤ T.w i

def Adds (T : Test G) : Prop := ∀ i, (T.J i).Adds

/-- A list of references matching the test. -/
abbrev Refs (T : Test G) (A : Lab K) := ∀ i, State (T.H i) A

def push (T : Test G) (e : Gate A B) (z : T.Refs A) : T.Refs B :=
  fun i => EN.push e (z i)

def tens (T : Test G) (z : T.Refs A) (u : T.Refs B) : T.Refs (A.prod B) :=
  fun i => z i ⊗ₑ u i

/-- Augmentation term (value to add to the degree). -/
def value (T : Test G) (z : T.Refs A) (x : State G A) : ℝ :=
  ∑ i, T.w i * T.J i x (z i)

/-- Lipschitz error control when replacing references. -/
def error (T : Test G) (z z' : T.Refs A) : ℝ :=
  ∑ i, T.w i * dist (z i) (z' i)

/-- Scale weights. -/
def scale (T : Test G) (a : ℝ) : Test G :=
  { T with w := fun i => a * T.w i }

def nil (G : Geo K) : Test G :=
  ⟨Empty, Empty.elim, fun i => i.elim, Empty.elim⟩

/-- One reference. -/
def single {H : Geo K} (J : Interaction G H) (w : ℝ) : Test G :=
  ⟨Unit, fun _ => H, fun _ => J, fun _ => w⟩

/-- Concatenate two lists. -/
def append (T U : Test G) : Test G where
  ι := T.ι ⊕ U.ι
  H := Sum.elim T.H U.H
  J := fun | Sum.inl i => T.J i | Sum.inr i => U.J i
  w := Sum.elim T.w U.w

def concat (T U : Test G) (z : T.Refs A) (z' : U.Refs A) : (T.append U).Refs A :=
  fun | Sum.inl i => z i | Sum.inr i => z' i

end Test
end OAI.NumberTheory.Langlands.BlochKato
