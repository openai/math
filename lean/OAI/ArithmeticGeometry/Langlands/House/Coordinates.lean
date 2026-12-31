module

public import Mathlib.NumberTheory.NumberField.House

/-!
# Comparing integral-basis coordinates and house
-/

public section

namespace OAI.ArithmeticGeometry.Langlands.House

open NumberField Module

variable (E : Type*) [Field E] [NumberField E]

theorem coordinate_bounds :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : 𝓞 E,
      ‖(RingOfIntegers.basis E).equivFun x‖ ≤ C * house (x : E) ∧
      house (x : E) ≤ C * ‖(RingOfIntegers.basis E).equivFun x‖ := by
  classical
  let b := RingOfIntegers.basis E
  obtain ⟨a, ha⟩ : ∃ a : ℝ, ∀ (x : 𝓞 E) i, ‖b.repr x i‖ ≤ a * house (x : E) := by
    have h := NumberField.house.basis_repr_norm_le_const_mul_house E
    simp only [Basis.repr_reindex, Finsupp.equivMapDomain_apply, Equiv.symm_symm,
      integralBasis_repr_apply, eq_intCast, Rat.cast_intCast, Complex.norm_intCast] at h
    simp only [Int.norm_eq_abs]
    exact ⟨_, fun x => (equivReindex E).surjective.forall.mpr (h x)⟩
  let d := ∑ i, house (b i : E)
  refine ⟨max (max 1 a) d, (le_max_left ..).trans (le_max_left ..), fun x => ⟨?_, ?_⟩⟩
  · have hp : 0 ≤ max (max 1 a) d := by positivity
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hp (house_nonneg _)), Basis.equivFun_apply]
    intro i
    exact (ha x i).trans <| mul_le_mul_of_nonneg_right
      ((le_max_right ..).trans (le_max_left ..)) (house_nonneg _)
  · rw [mul_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ d) (norm_nonneg _))
    change house ((algebraMap (𝓞 E) E) x) ≤ ‖b.equivFun x‖ * ∑ i, house (b i : E)
    nth_rw 1 [← b.sum_repr x]
    rw [map_sum, Finset.mul_sum]
    refine (house_sum_le_sum_house ..).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [zsmul_eq_mul, map_mul, map_intCast]
    refine (house_mul_le ..).trans <| mul_le_mul_of_nonneg_right ?_ (house_nonneg _)
    have h := norm_le_pi_norm (b.equivFun x) i
    rw [Int.norm_eq_abs] at h
    simpa only [house_intCast, Int.cast_abs, Basis.equivFun_apply] using h

end OAI.ArithmeticGeometry.Langlands.House
