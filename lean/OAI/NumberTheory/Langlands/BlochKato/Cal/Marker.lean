module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Stack
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.DeriveFintype

/-!
# Marker colors and shapes

Matrix markers `c`, `d` use a representation `R` and color `J` (to carry an integer).
`t` is their target. `source`, `target` are scalar auxiliaries. Positive dimensions
at theorem application. A generic scalar shear goes forward in level within a kind;
wiring does not need this order.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal

inductive Kind (R J : Type)
| c (r : R) (j : J)
| d (r : R) (j : J)
| t (r : R)
| source
| target
deriving DecidableEq, Fintype

@[ext]
structure Marker (R J : Type) where
  kind : Kind R J
  level : Fin 20
deriving DecidableEq, Fintype

variable {R J : Type}

/-- Which representation? none = trivial. -/
abbrev Kind.rep : Kind R J → Option R
  | .c r _ | .d r _ | .t r => some r
  | .source | .target => none

abbrev optDim (n : R → ℕ) : Option R → ℕ
  | some r => n r
  | none => 1

abbrev Kind.dim (n : R → ℕ) (k : Kind R J) : ℕ := optDim n k.rep

/-- A square array of scalar coordinates. -/
abbrev Sq (d : ℕ) := Fin d × Fin d

abbrev Kind.shape (n : R → ℕ) (k : Kind R J) : Type := Sq (k.dim n)

abbrev Marker.shape (n : R → ℕ) (m : Marker R J) : Type := m.kind.shape n

instance {n : R → ℕ} [∀ r, NeZero (n r)] (r : Option R) : NeZero (optDim n r) := by
  cases r <;> simp only [optDim] <;> infer_instance

end OAI.NumberTheory.Langlands.BlochKato.Cal
