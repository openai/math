module

public import OAI.AlgebraicGeometry.ZilberPink.Period.TensorCost
public import OAI.NumberTheory.Transcendence.Groups.Group.Relations

/-!
# Reach in a tensorSystem

Entries of the group expression on a family g are zero or monomials
(length bounded by cost) in entries of g, g⁻¹.
in particular uses the prior method as
in OAI.NumberTheory.Transcendence.IteratedPeriods.N.Height.Basic ReturnEstimates.eval
(adapting glEntries cases argument, there for heights).
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates

open Period OAI.NumberTheory.Transcendence
open Groups PeriodBounds Matrix

open scoped Pointwise

variable {n : Type} [Fintype n] [DecidableEq n] (g : ℂ → GL n ℂ)

abbrev alphabet : Set (ℂ → ℂ) := insert 0 (insert 1 (Set.range (fun j t => glEntries (g t) j)))

lemma reach (e : TensorExpr) :
    ∀ j, (fun t => glEntries (e.eval (g t)) j) ∈ alphabet g ^ cost e := by
  have h : 1 ∈ alphabet g := .inr (.inl rfl)
  induction e with
  | x =>
    rw [cost,pow_one]
    exact fun j => .inr (.inr ⟨j,rfl⟩)
  | one =>
    rw [cost,pow_one]
    rintro ⟨b,⟨⟩,⟨⟩⟩
    cases b <;> exact h
  | plus e f he hf =>
    rw [cost]
    have z : 0 ∈ alphabet g ^ max (cost e) (cost f) := by
      apply Set.pow_subset_pow_right h ((cost_pos e).trans_le (le_max_left ..))
      rw [pow_one]
      exact .inl rfl
    rintro ⟨b, i|i, j|j⟩
    · apply Set.pow_subset_pow_right h (le_max_left ..)
      specialize he (b,i,j); cases b <;> exact he
    · cases b <;> exact z
    · cases b <;> exact z
    · apply Set.pow_subset_pow_right h (le_max_right ..)
      specialize hf (b,i,j); cases b <;> exact hf
  | tens e f he hf =>
    rw [cost,pow_add]
    rintro ⟨b,i,j⟩
    have m := Set.mul_mem_mul (he (b,i.1,j.1)) (hf (b,i.2,j.2))
    cases b <;> exact m
  | dual e he =>
    rw [cost]
    rintro ⟨b,i,j⟩
    specialize he (!b,j,i); cases b <;> exact he

end OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
