module

import Mathlib.Analysis.Matrix.Order
public import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Criterion
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Unitary trick for a finite group

Over ℂ a representation admits a basis in which the matrices are unitary:
change basis according to the invariant positive Hermitian form obtained by averaging.
We use it here at the character level.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Matrix ComplexConjugate

variable {G n : Type*} [Group G] [Finite G] [Fintype n] [DecidableEq n]

open scoped MatrixOrder ComplexOrder in
private theorem unitarize (M : G →* Matrix n n ℂ) :
    ∃ U : G →* Matrix n n ℂ, (∀ g, U g⁻¹ = (U g)ᴴ) ∧ ∀ g, (U g).trace = (M g).trace := by
  let := Fintype.ofFinite G
  let H := ∑ g, (M g)ᴴ * M g
  have hH : H.PosDef := by
    refine posDef_sum Finset.univ_nonempty (fun g _ => ?_)
    change (star (M g) * M g).PosDef
    simpa using (Matrix.IsUnit.posDef_star_left_conjugate_iff ((Group.isUnit g).map M)).mpr
      PosDef.one
  obtain ⟨_, ⟨B, rfl⟩, hB⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp hH.isStrictlyPositive
  change H = (B : Matrix n n ℂ)ᴴ * B at hB
  let U : G →* Matrix n n ℂ :=
    { toFun g := B * M g * ↑B⁻¹
      map_one' := by simp
      map_mul' := by intros; simp [mul_assoc] }
  refine ⟨U, fun g => ?_, fun g => trace_units_conj _ _⟩
  have h : (M g)ᴴ * H * M g = H := by
    simpa [H, Finset.sum_mul, Finset.mul_sum, mul_assoc] using
      Equiv.sum_comp (Equiv.mulRight g) (fun x => (M x)ᴴ * M x)
  have hu : (U g)ᴴ * U g = 1 := by
    dsimp [U]
    rw [conjTranspose_mul, conjTranspose_mul]
    calc
      _ = (↑B⁻¹ : Matrix n n ℂ)ᴴ * ((M g)ᴴ * H * M g) * ↑B⁻¹ := by
            simp only [hB, mul_assoc]
      _ = 1 := by
        rw [h, hB, ← mul_assoc _ _ (↑B : Matrix n n ℂ), ← conjTranspose_mul]
        simp
  exact (left_inv_eq_right_inv hu (by rw [← map_mul, mul_inv_cancel, map_one])).symm

public section

namespace Representation
open _root_.Representation

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V)

/-- The character of a finite-dimensional complex representation of a finite group
comes from a unitary matrix model. -/
theorem exists_unitary_model :
    ∃ U : G →* Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ,
      (∀ g, U g⁻¹ = (U g)ᴴ) ∧ ∀ g, (U g).trace = ρ.character g := by
  let b := Module.finBasis ℂ V
  let M := (LinearMap.toMatrixAlgEquiv b).toAlgHom.toMonoidHom.comp ρ
  obtain ⟨U, hs, hu⟩ := unitarize M
  exact ⟨U, hs, fun g => (hu g).trans (LinearMap.trace_eq_matrix_trace ℂ b (ρ g)).symm⟩

theorem character_inv (g : G) : ρ.character g⁻¹ = conj (ρ.character g) := by
  obtain ⟨U, hs, hu⟩ := exists_unitary_model ρ
  rw [← hu, ← hu, hs, trace_conjTranspose]
  rfl

end Representation

end
end OAI.NumberTheory.BirchSwinnertonDyer
