module

public import OAI.NumberTheory.Langlands.AddCharacter
public import OAI.NumberTheory.Langlands.LocalFieldBasic
import OAI.NumberTheory.Langlands.AddCharacter.ScaleUltra
import OAI.NumberTheory.Langlands.AddCharacter.AddCharacterLog
import OAI.NumberTheory.Langlands.LocalFieldReal
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Scaling is transitive on nontrivial additive characters.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AddCharacter

variable {K : Type} [NontriviallyNormedField K] {ψ : AddCharacter K}

theorem scale_eq_one_iff (hψ : ψ ≠ 1) (a : K) :
    ψ.scale a = 1 ↔ a = 0 := by
  refine ⟨fun ha ↦ ?_, fun h ↦ h ▸ scale_zero ψ⟩
  by_contra hn
  exact hψ ((scale_unit_eq_one (Units.mk0 a hn)).mp ha)

theorem scale_injective (hψ : ψ ≠ 1) : Function.Injective ψ.scale := by
  intro a b h
  rw [← sub_eq_zero, ← scale_eq_one_iff hψ, sub_eq_add_neg,
    scale_add, scale_neg, h, mul_inv_cancel]

variable [LocalFld K]

theorem scale_surjective (hψ : ψ ≠ 1) : Function.Surjective ψ.scale := by
  rcases (LocalFld.dichotomy K).symm with h | h
  · exact scale_surjective_ultra hψ
  let := archAlgebra K
  have := LocalFld.finiteDimensional ℝ K
  let L : K →ₗ[ℝ] Module.Dual ℝ K :=
    (LinearMap.mul ℝ K).compr₂ ψ.logLinear.toLinearMap
  have hL (a x : K) : ψ.scale a x = Circle.exp (L a x) :=
    ψ.apply_circleExp (a * x)
  have surj : Function.Surjective L := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp
    intro a b hab
    exact scale_injective hψ (ext fun x => by rw [hL, hL, hab])
  intro χ
  obtain ⟨a, ha⟩ := surj χ.logLinear.toLinearMap
  exact ⟨a, ext fun x => by rw [hL, ha]; exact (χ.apply_circleExp x).symm⟩

theorem exists_unit_scale (hψ : ψ ≠ 1) {χ : AddCharacter K} (hχ : χ ≠ 1) :
    ∃ a : Kˣ, ψ.scale a = χ := by
  obtain ⟨a, rfl⟩ := scale_surjective hψ χ
  exact ⟨Units.mk0 a ((scale_eq_one_iff hψ a).not.mp hχ), rfl⟩

end OAI.NumberTheory.Langlands.AddCharacter
