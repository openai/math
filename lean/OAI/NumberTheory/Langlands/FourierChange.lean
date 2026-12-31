module

public import OAI.NumberTheory.Langlands.AddCharacter.LocalFourier
public import OAI.NumberTheory.Langlands.LocalScale

/-!
# Linear change of variables in Fourier transforms
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped SchwartzMap NNReal ENNReal

namespace OAI.NumberTheory.Langlands

open Matrix

namespace AddCharacter

open MeasureTheory.Langlands

variable {n : ℕ}

section General

variable {R : Type} [CommRing R] [TopologicalSpace R] [UnitVol R] [IsUnitVol R]
  [MeasurableSpace R] [BorelSpace R] (ψ : AddCharacter R)

theorem fourierWith_mul (μ : Measure R) [IsAddHaarMeasureForMapOrZero μ]
    (f : R → ℂ) (a : Rˣ) (y : R) :
    ψ.fourierWith μ (fun x => f (a * x)) y =
      (uvol a : ℂ)⁻¹ * ψ.fourierWith μ f (a⁻¹ * y) := by
  have h := (IsUnitVol.jacobian μ a).integral
    (fun x => (ψ (x * (a⁻¹ * y)) : ℂ) * f x)
  have he (x : R) : a * x * (a⁻¹ * y) = x * y := by
    rw [mul_comm (a : R), mul_assoc, Units.mul_inv_cancel_left]
  simpa only [he, Complex.real_smul, Complex.ofReal_inv] using! h

variable [MGL.CharactersDetermined R] [IsTopologicalRing R] [T2Space R]
  [LocallyCompactSpace R] [SecondCountableTopology R]

theorem fourierVecWith_vecMul (μ : Measure (Fin n → R)) [μ.IsAddHaarMeasure]
    (f : (Fin n → R) → ℂ) (g : MGL n R) (y : Fin n → R) :
    ψ.fourierVecWith μ (fun x => f (x ᵥ* g.val)) y =
      (MGL.detNorm g : ℂ)⁻¹ * ψ.fourierVecWith μ f (y ᵥ* (MGL.contragredient g).val) := by
  have he (x : Fin n → R) :
      (x ᵥ* g.val) ⬝ᵥ (y ᵥ* (MGL.contragredient g).val) = x ⬝ᵥ y := by
    change _ ⬝ᵥ (y ᵥ* (g⁻¹.val)ᵀ) = _
    rw [vecMul_transpose, dotProduct_mulVec, vecMul_vecMul, Units.mul_inv, vecMul_one]
  have h := (MGL.jacobian_vecMul μ g).integral
    (fun x => (ψ (x ⬝ᵥ (y ᵥ* (MGL.contragredient g).val)) : ℂ) * f x)
  simpa only [he, Complex.real_smul, Complex.ofReal_inv] using! h

end General

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]
  [MeasurableSpace K] [BorelSpace K] (ψ : AddCharacter K)

theorem fourier_mul (f : K → ℂ) (a : Kˣ) (y : K) :
    ψ.fourier (fun x => f (a * x)) y =
      ((modulus K a : ℝ) : ℂ)⁻¹ * ψ.fourier f (a⁻¹ * y) :=
  ψ.fourierWith_mul _ f a y

theorem fourierVec_vecMul (f : (Fin n → K) → ℂ) (g : MGL n K) (y : Fin n → K) :
    ψ.fourierVec (fun x => f (x ᵥ* g.val)) y =
      (MGL.detNorm g : ℂ)⁻¹ * ψ.fourierVec f (y ᵥ* (MGL.contragredient g).val) :=
  ψ.fourierVecWith_vecMul _ f g y

end AddCharacter

namespace IsLocalSB

variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  {n : ℕ}

theorem comp_mul_unit {f : R → ℂ} (hf : IsLocalSB f) (a : Rˣ) :
    IsLocalSB (fun x => f (a * x)) := by
  let e : R ≃ₜ+ R :=
    { toFun := fun x => a * x
      invFun := fun x => a⁻¹ * x
      left_inv := a.inv_mul_cancel_left
      right_inv := a.mul_inv_cancel_left
      map_add' := mul_add _
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  exact hf.comp e

theorem comp_vecMul_mgl {f : (Fin n → R) → ℂ} (hf : IsLocalSB f) (g : MGL n R) :
    IsLocalSB (fun x => f (x ᵥ* g.val)) := by
  let e : (Fin n → R) ≃ₜ+ (Fin n → R) :=
    { toFun := fun x => x ᵥ* g.val
      invFun := fun x => x ᵥ* g⁻¹.val
      left_inv := fun x => by dsimp only; rw [vecMul_vecMul, Units.mul_inv, vecMul_one]
      right_inv := fun x => by dsimp only; rw [vecMul_vecMul, Units.inv_mul, vecMul_one]
      map_add' := fun _ _ => add_vecMul ..
      continuous_toFun := continuous_id.matrix_vecMul continuous_const
      continuous_invFun := continuous_id.matrix_vecMul continuous_const }
  exact hf.comp e

end IsLocalSB
end OAI.NumberTheory.Langlands
