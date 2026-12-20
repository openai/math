module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.Margin
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Normalized vertical dimensions for matching margins. -/

public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Surf

open Jet Module

variable {k S ι₀ ι : Type} [Field k] [Fintype ι]
variable {n w : ℕ} [FiniteDimensional k (Band k S n w)]

variable (k S n w) in
lemma finrank_vertSide (m : ι → ℤ) :
    finrank k (vertSide m w : Submodule k (ι → Band k S n w)) =
      ∑ i, finrank k (filtration k S n (some w) .vert (m i)) := by
  let e : (vertSide m w : Submodule k (ι → Band k S n w)) ≃ₗ[k]
      (∀ i, filtration k S n (some w) .vert (m i)) :=
    { toFun := fun z i => ⟨z.val i, vertSide_iff.mp z.property i⟩
      invFun := fun z => ⟨fun i => (z i).val, vertSide_iff.mpr fun i => (z i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype]

variable [Fintype ι₀] [Nonempty ι] [Nonempty ι₀]
variable {m₀ : ι₀ → ℤ} {m : ι → ℤ}

lemma Matching.average (h : Matching m₀ m) (f : ℤ → ℝ) :
    (∑ i, f (m i)) / Fintype.card ι = (∑ i, f (m₀ i)) / Fintype.card ι₀ := by
  apply (div_eq_div_iff _ _).mpr
  · obtain ⟨_, _, e, he⟩ := h
    rw [← Fintype.card_congr e, ← Equiv.sum_comp e (fun i => f (m i))]
    simp [he, Fintype.sum_prod_type, ← Finset.mul_sum]
    ring
  · exact_mod_cast Fintype.card_ne_zero
  · exact_mod_cast Fintype.card_ne_zero

variable (k S n w) in
lemma Matching.ver (h : Matching m₀ m) :
    (finrank k (vertSide m w : Submodule k (ι → Band k S n w)) : ℝ) / Fintype.card ι =
      (finrank k (vertSide m₀ w : Submodule k (ι₀ → Band k S n w)) : ℝ) / Fintype.card ι₀ := by
  rw [finrank_vertSide, finrank_vertSide, Nat.cast_sum, Nat.cast_sum]
  exact h.average (fun a => finrank k (filtration k S n (some w) .vert a))

end OAI.AlgebraicGeometry.FunctionFieldBSD.Surf
