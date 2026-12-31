module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi

/-!
# Cubical incidence signs

Used for Koszul cubes. The last vertex has degree zero (each interval is a cofiber).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Cube

abbrev Vtx (n : ℕ) := Fin n → Bool

variable {n : ℕ}

/-- Minus the degree of a vertex. -/
def codim (s : Vtx n) : ℕ := ∑ i, if s i then 0 else 1

/-- Parity weight for an edge in direction i. -/
def parity (s : Vtx n) (i : Fin n) : ℤ :=
  (-1) ^ (∑ j, if j < i ∧ s j = false then 1 else 0 : ℕ)

/-- Incidence number; for an edge it is the product of -1 over preceding zeros. -/
def sign (s t : Vtx n) : ℤ := by
  classical exact if s ≤ t ∧ codim s = codim t + 1 then
    ∑ i, if s i ≠ t i then parity s i else 0
  else 0

theorem edge_of_ne {s t : Vtx n} (h : sign s t ≠ 0) :
    s ≤ t ∧ codim s = codim t + 1 := by
  by_contra nh
  exact h (ite_eq_right nh)

/-- Embedding of a face. -/
def face (i : Fin (n+1)) (b : Bool) (s : Vtx n) : Vtx (n+1) :=
  Fin.insertNth i b s

end OAI.NumberTheory.Langlands.Cube
