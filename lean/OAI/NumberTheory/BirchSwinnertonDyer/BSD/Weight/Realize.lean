module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Fr
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Wt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeGeometry
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Et
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeGal

/-!
# Hex theorem in `realizeN` language
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight

open BSD.Plate TensorProduct Module Filter ExtQ Function

section
variable {V : Type} [AddCommGroup V] [Module ℚ V]
variable {k : Type} [Field k] [CharZero k]
variable {W : Type} [AddCommGroup W] [Module k W]

private theorem advect [Algebra k ℂ] (s : End k (k ⊗[ℚ] V)) (t : End k W)
    (u : k ⊗[ℚ] V →ₗ[k] W) (inj : Injective u) (h : ∀ x, u (s x) = t (u x))
    {z : ℂ} (hz : End.HasEigenvalue (changeL (algebraMap k ℂ) s) z) :
    End.HasEigenvalue (t.baseChange ℂ) z := by
  have e : u ∘ₗ s = t ∘ₗ u := LinearMap.ext h
  rw [changeL_algebraMap] at hz
  obtain ⟨x,hx⟩ := hz.exists_hasEigenvector
  rw [End.hasEigenvector_iff, End.mem_eigenspace_iff] at hx
  rcases hx with ⟨hx,nx⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hx
  have d := congrArg (tower k ℂ).symm hx
  rw [LinearEquiv.symm_apply_apply, map_smul] at d
  rw [End.hasEigenvalue_iff, Submodule.ne_bot_iff]
  refine ⟨u.baseChange ℂ ((tower k ℂ).symm x), End.mem_eigenspace_iff.mpr ?_, ?_⟩
  · rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, ← e,
      LinearMap.baseChange_comp, LinearMap.comp_apply, d, map_smul]
  · exact (map_ne_zero_iff _ ((BC.injective_bc ℂ).mpr inj)).mpr (by simpa)

end

variable {R : Type} [CommRing R]
variable (X : QP R) (b : R →+* K) (j : ℤ)

/-- Approximate weight bounds, stated for the dyadic realization. -/
theorem eventually_weight_realizeN {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ f in Fr.filter, ∀ (i : ℚ_[2] →+* ℂ) (z : ℂ),
      End.HasEigenvalue (changeL i ((X.realizeN b j).ρ f.g)) z →
      z ≠ 0 ∧ j - ε ≤ wt f.q z ∧ wt f.q z ≤ 2 * j + ε ∧
      (X.Proj → wt f.q z ≤ j + ε) := by
  filter_upwards [eventually_weight X b 2 j he] with f hf
  intro i z hz
  let := i.toAlgebra
  exact hf z (advect ((X.realizeN b j).ρ f.g) _ (Sing.inflateN _ _ _)
    (Sing.inflateN_injective ..) (X.inflateN_realizeN_ρ b j f.g) hz)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight
