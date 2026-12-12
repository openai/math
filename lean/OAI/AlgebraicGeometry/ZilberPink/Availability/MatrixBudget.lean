module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.CostClasses
public import OAI.AlgebraicGeometry.ZilberPink.Availability.MatrixCost

/-! Budgets for poly-cost matrices. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open scoped Kronecker

open Nonstandard
variable [M : World] [Arith M] {u : ★ℝ}
variable {K : Type} [CommRing K] [Readout (★ℝ) K]
variable {i j : Type}

lemma exists_cost [Giant u] {x} (h : Poly u x) : ∃ d : ℕ, Cost u d x := by
  obtain ⟨d,e⟩ := h
  exact ⟨_,(cost_pow Giant.huge d).of_le e⟩

lemma MaxEntry.cost [Finite i] [Finite j] [Giant u] {A : Matrix i j K} (h : MaxEntry (Poly u) A) :
    ∃ d : ℕ, MaxEntry (Cost u d) A := by
  choose d e using fun x : i × j => exists_cost (h x.1 x.2)
  obtain ⟨n,t⟩ := (Set.finite_range d).bddAbove
  exact ⟨n,fun r s => (e (r,s)).mono (by exact_mod_cast (show d (r,s) ≤ n from t ⟨_,rfl⟩))⟩

variable [Fintype i] [DecidableEq i]

lemma Both.cost [Giant u] {g : GL i K} (h : Both (Poly u) g) :
    ∃ d : ℕ, Both (Cost u d) g := by
  obtain ⟨m,x⟩ := h.val.cost
  obtain ⟨n,y⟩ := h.back.cost
  exact ⟨max m n, x.relax (.cost (by exact_mod_cast le_max_left m n)),
    y.relax (.cost (by exact_mod_cast le_max_right m n))⟩

end OAI.AlgebraicGeometry.ZilberPink.Availability
