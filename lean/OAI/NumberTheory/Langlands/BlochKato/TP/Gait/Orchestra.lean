module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Label
public import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.Weight
public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Defs

/-!
# Instrumenting equations with Gear label-tests
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Set Filter Concerto
open scoped NNReal ENNReal Topology

namespace Gait

variable {K : Type} [Group K] [TopologicalSpace K]

variable (K) in
/-- Low-level analytic-equation data over labels. -/
structure Orchestra (E : Point) where
  X : ℕ → ℕ → Type
  [add : ∀ x k, AddCommGroup (X x k)]
  [mod : ∀ x k, Module E.R (X x k)]
  voice : ∀ x k, ACloud E (X x k)
  lower : ∀ x {j k}, j ≤ k → X x k →ₗ[E.R] X x j
  gear : ∀ x y (l : Label K) k, Set (X x k × X y (l.next k))

namespace Orchestra

attribute [instance] add mod

variable {E : Point} (O : Orchestra K E)

abbrev rate (v : ℕ → ℝ≥0) (pos : ∀ k, 0 < v k) : Concerto E v where
  X := O.X
  voice := O.voice
  lower := O.lower
  w_pos := pos
  Edge _ _ := Label K
  lag := Label.next
  gear := fun {x y} => O.gear x y

abbrev standard : Concerto E Amp.w :=
  O.rate Amp.w Amp.w_pos

/-- Analytic equation on a pair of streams, for one label. -/
abbrev Eqn (x y : ℕ) (l : Label K) (u : O.standard.Stream x) (v : O.standard.Stream y) :
    Prop := O.standard.Horizontal (x := x) (y := y) l u v

end Orchestra

/-- The color-thickened test set at half-span bound η. -/
def tests (η : ℝ) (x y : ℕ) : Set (Label K) := {l | x ≠ y ∧ l.Allowed η}

namespace Orchestra

variable {E : Point} (O : Orchestra K E)

/-- The solution predicate at the standard rate, with maximal test family. -/
def solved (A : Finset ℕ) (z : O.standard.Score) : Prop :=
  O.standard.Solution A (tests 0.06) z

/-- The corresponding Banach gauge (assuming Ready, real-vector
object on its tame submodule). -/
abbrev auditorium (A : Finset ℕ) : ACloud E O.standard.Score :=
  O.standard.hall A (tests 0.06)
