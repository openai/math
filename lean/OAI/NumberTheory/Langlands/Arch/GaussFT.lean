module

public import OAI.NumberTheory.Langlands.Arch.TestAPI
public import OAI.NumberTheory.Langlands.StdCharacter
public import OAI.NumberTheory.Langlands.RCLike
import OAI.Analysis.Langlands.GaussFT
import OAI.Analysis.Langlands.GaussDensity
import Mathlib.RingTheory.Trace.Basic
import OAI.NumberTheory.Langlands.Arch.Quad

/-!
# Density and Fourier closure of the archimedean test families
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Arch

open Analysis.Langlands

open Matrix
open scoped SchwartzMap Matrix.Norms.Elementwise

attribute [local instance low] archAlgebra

variable {m n : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]

attribute [local instance low] LocalFld.finiteDimensional
open scoped ComplexConjugate

lemma scalQuad_trace (x : K) :
    scalQuad x = Algebra.trace ℝ K (x * archStar K x) := by
  let := archRCLike K
  have h : x * archStar K x = algebraMap ℝ K (‖x‖^2) := by
    rw [map_pow]; exact RCLike.mul_conj x
  rw [scalQuad, absDegree_eq_real_finrank, h, Algebra.trace_algebraMap, nsmul_eq_mul]

lemma scalQuad_star (x : K) : scalQuad (archStar K x) = scalQuad x := by
  let := archRCLike K
  have h : ‖archStar K x‖ = ‖x‖ := RCLike.norm_conj _
  simp [scalQuad, h]

lemma scalQuad_polar (x y : K) :
    2 * Algebra.trace ℝ K (x*y) =
      scalQuad (x + archStar K y) - scalQuad x - scalQuad (archStar K y) := by
  let := archRCLike K
  have h (z) : archStar K z = conj z := rfl
  have ht : Algebra.trace ℝ K (conj (x*y)) = Algebra.trace ℝ K (x*y) :=
    Algebra.trace_eq_of_algEquiv RCLike.conjAe _
  rw [map_mul, mul_comm] at ht
  simp only [scalQuad_trace, h, map_add, RingHomCompTriple.comp_apply, RingHom.id_apply,
    add_mul, mul_add, ht]
  ring

variable {ι : Type} [Fintype ι]

private def traceDot : (ι → K) →ₗ[ℝ] (ι → K) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => Algebra.trace ℝ K (x ⬝ᵥ y))
    (by simp [add_dotProduct]) (by simp [smul_dotProduct])
    (by simp [dotProduct_add]) (by simp [dotProduct_smul])

private lemma dual : IsDualQuad (traceDot (K := K) (ι := ι)) vecQuad vecQuad := by
  intro y
  refine ⟨fun i => archStar K (y i), by simp [vecQuad, scalQuad_star], fun x => ?_⟩
  change 2 * Algebra.trace ℝ K (x ⬝ᵥ y) = _
  simp [vecQuad, dotProduct, Finset.mul_sum, scalQuad_polar, Finset.sum_sub_distrib]

private lemma perf : (traceDot (K := K) (ι := ι)).IsPerfPair := by
  have hi : Function.Injective (traceDot (K := K) (ι := ι)) := by
    classical
    rw [injective_iff_map_eq_zero]
    intro x hx
    funext i
    by_contra hne
    have h := DFunLike.congr_fun hx (Pi.single i (x i)⁻¹)
    change Algebra.trace ℝ K (x ⬝ᵥ _) = 0 at h
    rw [dotProduct_single, mul_inv_cancel₀ hne, ← map_one (algebraMap ℝ K), Algebra.trace_algebraMap, nsmul_eq_mul, mul_one,
      ← absDegree_eq_real_finrank] at h
    exact (absDegree_pos K).ne' (by exact_mod_cast h)
  refine .of_injective hi ?_
  rw [show (traceDot (K := K) (ι := ι)).flip = traceDot by
    ext x y
    exact congrArg (Algebra.trace ℝ K) (dotProduct_comm y x)]
  exact hi

lemma vecGauss_dense (n : ℕ) :
    Dense (vecGauss n K : Set 𝓢(Fin n → K, ℂ)) :=
  dense_gaussSubmodule isPosQuad_vecQuad

lemma matGauss_dense (m n : ℕ) :
    Dense (matGauss m n K : Set 𝓢(Matrix (Fin m) (Fin n) K, ℂ)) :=
  dense_gaussSubmodule isPosQuad_matQuad

private lemma quad_curry (x : Fin m × Fin n → K) :
    matQuad (matCurry _ _ K x) = vecQuad x := by
  rw [vecQuad, Fintype.sum_prod_type]; rfl

variable [MeasurableSpace K] [BorelSpace K] [VecFourier] {ψ : AddCharacter K}

lemma vecFT_mem_gauss (hψ : IsStdCharacter ψ) (hne : ψ ≠ 1) {f : 𝓢(ι → K, ℂ)}
    (hf : f ∈ gaussSubmodule vecQuad) : vecFT ψ f ∈ gaussSubmodule vecQuad := by
  have := perf (K := K) (ι := ι)
  have he : vecFT ψ f = pairFTCLM traceDot (MeasureTheory.Measure.pi fun _ => ψ.haar) f := by
    ext y
    rw [coe_vecFT hne, pairFTCLM_apply, pairFT, AddCharacter.fourierVec,
      AddCharacter.fourierVecWith]
    simp_rw [hψ.arch]
    rfl
  rw [he]
  exact pairFT_mem_gauss _ isPosQuad_vecQuad dual hf

lemma matFT_mem_gauss (hψ : IsStdCharacter ψ) (hne : ψ ≠ 1)
    {P : 𝓢(Matrix (Fin m) (Fin n) K, ℂ)} (hP : P ∈ matGauss m n K) :
    matFT ψ P ∈ matGauss m n K := by
  have hv : toVec P ∈ gaussSubmodule vecQuad := by
    obtain ⟨p, hp, h⟩ := hP
    refine ⟨_, hp.comp (matCurry _ _ K).toLinearMap, fun x => ?_⟩
    rw [← quad_curry]
    exact h _
  obtain ⟨p, hp, h⟩ := vecFT_mem_gauss hψ hne hv
  rw [matFT_eq hne]
  refine ⟨_, hp.comp (matCurry _ _ K).symm.toLinearMap, fun x => ?_⟩
  specialize h ((matCurry _ _ K).symm x)
  rw [← quad_curry, ContinuousLinearEquiv.apply_symm_apply] at h
  exact h

end OAI.NumberTheory.Langlands.Arch
