module

public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.DeriveFintype


@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Detection

open Module
open scoped TensorProduct

variable {k C ι : Type} [Field k] [CommRing C] [Algebra k C] {q : ℕ}

/-- Positions of the q+1 slots. Slot 0 is positive; the others are negative. -/
abbrev Pos (q : ℕ) := Fin (q+1)

/-- Free corner of rank ι, with subspaces H, V, Hplus. -/
structure Slot (k C ι : Type) [Field k] [CommRing C] [Algebra k C] where
  H : Submodule k (ι → C)
  V : Submodule k (ι → C)
  Hplus : Submodule k (ι → C)

inductive Tag
  | full
  | H
  | V
  | Hplus
deriving DecidableEq

instance : Fintype Tag where
  elems := {Tag.full, Tag.H, Tag.V, Tag.Hplus}
  complete t := by cases t <;> simp

/-- Input constraint for a single corner. -/
def Slot.space (S : Slot k C ι) : Tag → Submodule k (ι → C)
  | .full => ⊤
  | .H => S.H
  | .V => S.V
  | .Hplus => S.Hplus

/-- Uniform finite rank test on q+1 slots. -/
structure Test (C : Type) (q : ℕ) where
  Row : Type
  Col : Type
  Term : Type
  [rowFin : Fintype Row]
  [colFin : Fintype Col]
  [termFin : Fintype Term]
  tag : Col → Pos q → Tag
  coeff : Row → Col → Term → Pos q → C

attribute [instance] Test.rowFin Test.colFin Test.termFin

namespace Test
variable (T : Test C q)

/-- The output on a single column and a pure input. -/
def run (k : Type) [Field k] [Algebra k C] (a : T.Col) (v : Pos q → ι → C) :
    T.Row → (⨂[k] _ : Pos q, ι → C) :=
  fun r => ∑ t : T.Term, ⨂ₜ[k] i, (T.coeff r a t i) • (v i)

variable (S : Pos q → Slot k C ι)

/-- Output span. -/
def output : Submodule k (T.Row → (⨂[k] _ : Pos q, ι → C)) :=
  Submodule.span k {x | ∃ (a : T.Col) (v : Pos q → ι → C),
    (∀ i, v i ∈ (S i).space (T.tag a i)) ∧ T.run k a v = x}

def rank : ℕ := finrank k (T.output S)

/-- Rank normalized by the product of slot ranks. -/
def score [Fintype ι] : ℝ :=
  (T.rank S : ℝ) / (Fintype.card ι : ℝ)^(q+1)

end Test

end OAI.AlgebraicGeometry.FunctionFieldBSD.Detection
