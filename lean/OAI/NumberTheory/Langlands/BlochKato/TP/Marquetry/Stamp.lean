module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Board
public import OAI.NumberTheory.Langlands.BlochKato.TP.Ob
public import Mathlib.Basic.NNReal.Basic

/-! The modules in which the finite comparison test is formulated. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry

open FIN
open scoped NNReal

/-- Coefficient lattices at each axis, at a given level.
Starting at base, either release to glass,
or come up the brick–wood–crown chain.
-/
inductive Layer
| base | glass | brick | wood | crown

open Layer

inductive Step : Layer → Layer → Prop
| rise : Step base brick
| fall : Step base glass
| restore : Step brick wood
| climb : Step wood crown

structure Seat (R : Type) [Ring R] (J : Finset ℕ) where
  cold : Layer → ↥J → Ob R
  /-- The peeled output. -/
  leaf : ↥J → Ob R
  step {l l' : Layer} : Step l l' → ∀ i, cold l i →ₗ[R] cold l' i
  peel (i) : cold wood i →ₗ[R] leaf i

/-- Tower with depth D. -/
structure Shelf (R : Type) [Ring R] (J : Finset ℕ) where
  seat : ℝ≥0 → Seat R J
  rel {D D' : ℝ≥0} (le : D ≤ D') (l i) : (seat D').cold l i →ₗ[R] (seat D).cold l i

variable {R : Type} [Ring R] {J : Finset ℕ}

namespace Seat

variable (s : Seat R J)

/-- The input. -/
abbrev root := s.cold brick
/-- The output. -/
abbrev twig := s.cold wood
abbrev low := s.cold base
/-- Unmodified. -/
abbrev nom := s.cold glass

abbrev rise := s.step .rise
abbrev fall := s.step .fall
abbrev restore := s.step .restore

/-- The map at whose kernel the split part lies. -/
def shave : (∀ i, s.twig i) →ₗ[R] (∀ i, s.leaf i) :=
  LinearMap.pi fun i => s.peel i ∘ₗ LinearMap.proj i

end Seat


structure Stamp (s : Seat R J) where
  edge (e : Edge J) : Submodule R (s.root e.x × s.root e.y)
  result : Submodule R (∀ i, s.twig i)

namespace Stamp

variable {s : Seat R J} (U : Stamp s)

def Pass (u : ∀ i, s.root i) : Prop :=
  ∀ e : Edge J, (u e.x, u e.y) ∈ U.edge e

def Prints : Prop :=
  ∀ v, v ∈ U.result ↔ ∃ u, U.Pass u ∧ ∀ i, s.restore i (u i) = v i

end Stamp


end OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry
