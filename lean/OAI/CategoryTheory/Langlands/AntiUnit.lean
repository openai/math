module

public import OAI.NumberTheory.Langlands.HarmonicCoeff

/-!
# Antiunitary-induced duality
-/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands.AntiUnit

open TensorProduct InnerProductSpace
open scoped InnerProductSpace ComplexConjugate

variable {V W X Y : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (D : V ≃ₗᵢ⋆[ℂ] W) (c : X ≃ₗᵢ⋆[ℂ] Y)

lemma inner_D (x y : V) : ⟪D x, D y⟫_ℂ = conj ⟪x, y⟫_ℂ := by
  have hr (v : V) : (⟪D x, D v⟫_ℂ).re = (⟪x, v⟫_ℂ).re := by
    have h := congrArg (· ^ 2) (D.norm_map (x + v))
    rw [map_add, norm_add_sq (𝕜 := ℂ), norm_add_sq (𝕜 := ℂ), D.norm_map, D.norm_map] at h
    simpa using h
  refine Complex.ext (hr y) ?_
  rw [Complex.conj_im]
  simpa only [D.map_smulₛₗ, inner_smul_right, Complex.conj_I, neg_mul, Complex.neg_re,
    Complex.I_mul_re, neg_neg] using hr (Complex.I • y)

lemma inner_symm (x : V) (y : W) :
    ⟪D.symm y, x⟫_ℂ = ⟪D x, y⟫_ℂ := by
  obtain ⟨y,rfl⟩ := D.surjective y
  rw [D.symm_apply_apply, inner_D, inner_conj_symm]

def tensor : V ⊗[ℂ] X ≃ₗᵢ⋆[ℂ] W ⊗[ℂ] Y where
  __ := TensorProduct.congr D.toLinearEquiv c.toLinearEquiv
  norm_map' z := by
    let T := TensorProduct.congr D.toLinearEquiv c.toLinearEquiv
    have h u v : ⟪T u, T v⟫_ℂ = conj ⟪u, v⟫_ℂ := by
      induction u with
      | add _ _ h h' => rw [map_add, inner_add_left, h, h', inner_add_left, map_add]
      | tmul x y =>
        induction v with
        | add _ _ h h' => rw [map_add, inner_add_right, h, h', inner_add_right, map_add]
        | tmul x' y' => simp [T, inner_tmul, inner_D]
    change ‖T z‖ = ‖z‖
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ) z, h]
    rfl

lemma tensor_tmul (x : V) (y : X) :
    tensor D c (x ⊗ₜ y) = D x ⊗ₜ c y :=
  TensorProduct.congr_tmul D.toLinearEquiv c.toLinearEquiv x y

def restrict (S : Submodule ℂ V) (T : Submodule ℂ W)
    (h : ∀ x, x ∈ S ↔ D x ∈ T) : S ≃ₗᵢ⋆[ℂ] T where
  toFun x := ⟨D x.val, (h _).1 x.prop⟩
  invFun y := ⟨D.symm y.val, (h _).2 (by rw [D.apply_symm_apply]; exact y.prop)⟩
  left_inv x := Subtype.ext (D.symm_apply_apply _)
  right_inv y := Subtype.ext (D.apply_symm_apply _)
  map_add' x y := Subtype.ext (D.map_add _ _)
  map_smul' a x := Subtype.ext (D.map_smulₛₗ _ _)
  norm_map' x := D.norm_map x.val

/-- Riesz perfection in both variables. -/
def Perfect (p : V → W → ℂ) : Prop :=
  (∃ e : V ≃L[ℂ] StrongDual ℂ W, ∀ x y, e x y = p x y) ∧
  (∃ e : W ≃L[ℂ] StrongDual ℂ V, ∀ y x, e y x = p x y)

variable [CompleteSpace W]

private lemma dualLeft {a : ℂ} (ha : a ≠ 0) :
    ∃ e : V ≃L[ℂ] StrongDual ℂ W, ∀ x y, e x y = a * ⟪D x, y⟫_ℂ := by
  let e : V ≃ₗᵢ[ℂ] StrongDual ℂ W := D.trans (toDual ℂ W)
  exact ⟨Units.mk0 a ha • e.toContinuousLinearEquiv, fun _ _ => rfl⟩

theorem perfect [CompleteSpace V] {a : ℂ} (ha : a ≠ 0) :
    Perfect (fun x y => a * ⟪D x, y⟫_ℂ) := by
  refine ⟨dualLeft D ha, ?_⟩
  simpa only [inner_symm D] using dualLeft D.symm ha

end OAI.CategoryTheory.Langlands.AntiUnit
