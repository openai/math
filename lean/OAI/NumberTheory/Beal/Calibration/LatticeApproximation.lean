module

public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ArchApprox
open NumberField Module Filter
open scoped ComplexConjugate Topology

variable {K : Type*} [Field K] [NumberField K]

lemma exists_coeff (v : (K →+* ℂ) → ℂ) :
    ∃ a : Free.ChooseBasisIndex ℤ (𝓞 K) → ℝ, ∀ σ : K →+* ℂ,
      ∑ i, a i * σ (RingOfIntegers.basis K i) = (v σ + conj (v (star σ))) / 2 := by
  let z := (canonicalEmbedding.latticeBasis K).repr v
  have hv (σ : K →+* ℂ) :
      ∑ i, z i * σ (RingOfIntegers.basis K i) = v σ := by
    have h := congrFun ((canonicalEmbedding.latticeBasis K).sum_repr v) σ
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      canonicalEmbedding.latticeBasis_apply, integralBasis_apply] at h
    exact h
  refine ⟨fun i => (z i).re, fun σ => ?_⟩
  rw [← hv σ, ← hv (star σ), map_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Complex.re_eq_add_conj, add_div, add_mul, div_mul_eq_mul_div, div_mul_eq_mul_div,
    map_mul, add_div]
  simp

lemma rounding :
    ∃ C : ℝ, ∀ v : (K →+* ℂ) → ℂ, (∀ σ, v (star σ) = conj (v σ)) →
      ∃ x : 𝓞 K, ∀ σ : K →+* ℂ, ‖σ x - v σ‖ ≤ C := by
  refine ⟨∑ σ : K →+* ℂ, ∑ i, ‖σ (RingOfIntegers.basis K i)‖, fun v hv => ?_⟩
  obtain ⟨a, ha⟩ := exists_coeff v
  simp only [hv, starRingEnd_self_apply, add_self_div_two] at ha
  refine ⟨∑ i, ⌊a i⌋ • RingOfIntegers.basis K i, fun σ => ?_⟩
  apply le_trans _ (Finset.single_le_sum
    (f := fun σ : K →+* ℂ => ∑ i, ‖σ (RingOfIntegers.basis K i)‖)
    (fun _ _ => by positivity) (Finset.mem_univ σ))
  let f := σ.comp (algebraMap (𝓞 K) K)
  change ‖f _ - v σ‖ ≤ _
  rw [map_sum, ← ha, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  change ‖f _ - _ * f (RingOfIntegers.basis K i)‖ ≤ _
  rw [map_zsmul, zsmul_eq_mul, ← sub_mul, norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  rw [← Complex.ofReal_intCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one (a i)],
    by linarith [Int.floor_le (a i)]⟩

lemma approximate (v : (K →+* ℂ) → ℂ) (hv : ∀ σ, v (star σ) = conj (v σ)) :
    ∃ x : ℕ → 𝓞 K, ∀ σ : K →+* ℂ,
      Tendsto (fun n : ℕ => (n : ℂ)⁻¹ * σ (x n)) atTop (𝓝 (v σ)) := by
  obtain ⟨C, h⟩ := rounding (K := K)
  choose x hx using fun n : ℕ => h (fun σ => n * v σ) (by simp [hv])
  refine ⟨x, fun σ => tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (.of_forall (fun _ => norm_nonneg _)) ?_
      (tendsto_const_nhds.div_atTop (a := C) tendsto_natCast_atTop_atTop))⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [le_div_iff₀' (by positivity), ← Complex.norm_natCast, ← norm_mul, mul_sub,
    mul_inv_cancel_left₀ (by exact_mod_cast hn.ne' : (n : ℂ) ≠ 0)]
  exact hx n σ

end OAI.NumberTheory.Beal.ArchApprox
