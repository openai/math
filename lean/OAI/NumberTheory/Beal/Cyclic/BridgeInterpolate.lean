module

public import OAI.NumberTheory.Beal.Spectral
import Mathlib.LinearAlgebra.Lagrange

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic

open Real Filter Topology NumberField
open scoped ComplexConjugate nonZeroDivisors

private theorem interpolate (f : ℂ → ℝ) (hf : ∀ z, f (conj z) = f z) (Z : Finset ℂ) :
    ∃ n, ∃ c : Fin n → ℝ, ∀ z ∈ Z, ∑ k, (c k : ℂ) * z^k.val = (f z : ℂ) := by
  classical
  let T := Z ∪ Z.image (conj)
  let p := Lagrange.interpolate T id (fun z ↦ (f z : ℂ))
  let n := p.natDegree + 1
  let b (k : Fin n) := p.coeff k.val
  have h (z : ℂ) (hz : z ∈ T) : ∑ k, b k * z^k.val = (f z : ℂ) := by
    have hp : p.eval z = (f z : ℂ) :=
      Lagrange.eval_interpolate_at_node (v := id) _ (Set.injOn_id _) hz
    rw [Polynomial.eval_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at hp
    exact hp
  refine ⟨n, fun k ↦ (b k).re, fun z hz ↦ ?_⟩
  have h' := congrArg (conj) (h (conj z)
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)))
  simp only [map_sum, map_mul, map_pow, starRingEnd_self_apply, hf, Complex.conj_ofReal] at h'
  apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by simp)
  rw [Finset.mul_sum, two_mul (f z : ℂ)]
  have h'' (k : Fin n) : (2:ℂ) * ((b k).re * z^k.val) =
      b k * z^k.val + conj (b k) * z^k.val := by
    rw [← add_mul, Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_assoc]
  simp_rw [h'']
  rw [Finset.sum_add_distrib, h z (Finset.mem_union_left _ hz), h']

variable {K : Type} [Field K] [NumberField K] {ι : Type*} [Finite ι]

private theorem clear_denoms (u : ι → K) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ v : ι → 𝓞 K, ∀ i, v i = d * u i := by
  obtain ⟨⟨b, d, hd, hb⟩, hi⟩ := IsLocalization.exist_integer_multiples_of_finite
    (Algebra.algebraMapSubmonoid (𝓞 K) ℤ⁰) u
  subst b
  choose v hv using hi
  refine ⟨d, nonZeroDivisors.ne_zero hd, v, fun i ↦ ?_⟩
  simpa [Algebra.smul_def] using hv i

private theorem round_coeff (x : ℝ) (d : ℤ) (hd : d ≠ 0) :
    ∃ a : ℕ → ℤ, Tendsto (fun n : ℕ ↦ (n:ℂ)⁻¹ * (a n * (d:ℂ))) atTop (𝓝 (x:ℂ)) := by
  let y := x / (d:ℝ)
  let a (n : ℕ) := ⌊(n:ℝ) * y⌋
  have h : Tendsto (fun n : ℕ ↦ (n:ℝ)⁻¹ * a n) atTop (𝓝 y) := by
    have hi := tendsto_natCast_atTop_atTop (R := ℝ)
    have hl : Tendsto (fun n : ℕ ↦ y - (n:ℝ)⁻¹) atTop (𝓝 y) := by
      simpa using (tendsto_const_nhds (x := y)).sub (tendsto_inv_atTop_zero.comp hi)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      rw [le_inv_mul_iff₀ (by positivity), mul_sub, mul_inv_cancel₀ (by positivity)]
      exact (Int.sub_one_lt_floor _).le
    · filter_upwards [eventually_gt_atTop 0] with n hn
      exact (inv_mul_le_iff₀ (by positivity)).mpr (Int.floor_le _)
  refine ⟨a, ?_⟩
  have h' := h.mul_const (d:ℝ)
  rw [show y * d = x from div_mul_cancel₀ x (by exact_mod_cast hd)] at h'
  simpa [mul_assoc] using h'.ofReal

/-- Simultaneous rescaling. Produces equivariant scalars `h n` depending
only on the slope, normalizing archimedean size while clearing denominators. -/
theorem exists_balancing {κ : Type*} [Finite κ]
    (t : ι → K) (u : ι → κ → K) (f : ℂ → ℝ) (hf : ∀ z, f (conj z) = f z) :
    ∃ h : ℕ → K → K, ∃ v : ℕ → ι → κ → 𝓞 K,
      (∀ n i j, (v n i j : K) = h n (t i) * u i j) ∧
      (∀ n z (τ : Gal(K/ℚ)), τ (h n z) = h n (τ z)) ∧
      (∀ i (σ : K →+* ℂ), Tendsto (fun n : ℕ ↦ (n:ℂ)⁻¹ * σ (h n (t i)))
        atTop (𝓝 (f (σ (t i)) : ℂ))) := by
  let emb (p : ι × (K →+* ℂ)) := p.2 (t p.1)
  obtain ⟨m, c, hc⟩ := interpolate f hf (Set.finite_range emb).toFinset
  obtain ⟨d, hd, b, hb⟩ := clear_denoms (fun p : ι × κ × Fin m ↦
    t p.1 ^ p.2.2.val * u p.1 p.2.1)
  choose a ha using fun k ↦ round_coeff (c k) d hd
  let h (n : ℕ) (z : K) := ∑ k : Fin m, ((a k n:K) * d) * z^k.val
  refine ⟨h, fun n i j ↦ ∑ k, a k n * b (i, j, k), ?_, ?_, ?_⟩
  · intro n i j
    change algebraMap (𝓞 K) K _ = _
    dsimp only [h]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    rw [map_mul, map_intCast]
    change _ * (b (i, j, k) : K) = _
    rw [hb]
    simp only [mul_assoc]
  · simp [h]
  · intro i σ
    rw [← hc _ ((Set.finite_range emb).mem_toFinset.mpr ⟨(i, σ), rfl⟩)]
    simp only [h, map_sum, map_mul, map_pow, map_intCast, Finset.mul_sum]
    exact tendsto_finsetSum _ fun k _ ↦ by
      simpa only [mul_assoc] using (ha k).mul_const (σ (t i) ^ k.val)

end OAI.NumberTheory.Beal.Cyclic
