module

public import OAI.NumberTheory.Langlands.MatrixLieAlgebra
import OAI.NumberTheory.Langlands.LieInstance
import OAI.NumberTheory.Langlands.MatLie.Realization
import OAI.NumberTheory.Langlands.LieAlg.LieExp
import OAI.NumberTheory.Langlands.Matrix.Frobenius

/-!
# Bi-Lipschitz coordinates for cubing compact Lie groups
-/

noncomputable section

open Filter Topology

namespace OAI.Analysis.Langlands.Energy.Cubing

open NumberTheory.Langlands

/-- Compact coordinates normalized nonexpanding, with a fixed
dyadic offset giving a modulus in the other direction. -/
public structure Coords (G : Type*) [Group G] [TopologicalSpace G] where
  m : ℕ
  f : G → Fin m → ℝ
  cont : Continuous f
  bound (g i) : |f g i| ≤ 1
  lip (g : G) (x : LieAlg G) : dist (f g) (f (g * LieAlg.exp x)) ≤ ‖x‖
  d : ℕ
  small (n : ℕ) {g h} : dist (f g) (f h) ≤ (2 ^ (d+n))⁻¹ →
    ∃ x, ‖x‖ ≤ (2 ^ n)⁻¹ ∧ LieAlg.exp x = g⁻¹ * h

variable {G : Type*} [Group G] [TopologicalSpace G] [IsCompactLie G]

private lemma normalize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : G → E} (hc : Continuous F)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (upper : ∀ (x : LieAlg G), ‖x‖ < δ → ∀ g,
      dist (F g) (F (g * LieAlg.exp x)) ≤ 2 * ‖x‖)
    (lower : ∀ g h, dist (F g) (F h) < ε →
      ∃ x, ‖x‖ ≤ 2 * dist (F g) (F h) ∧ LieAlg.exp x = g⁻¹ * h) :
    Nonempty (Coords G) := by
  let L := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  let P := ‖L.toContinuousLinearMap‖
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn (L.continuous.comp hc).continuousOn
  obtain ⟨A, hA, h₁, h₂, h₃⟩ : ∃ A : ℝ, 0 < A ∧ B ≤ A ∧ P * 2 ≤ A ∧ 2 * B ≤ A * δ := by
    obtain ⟨A, h⟩ := exists_gt (max (max 0 B) (max (P * 2) (2 * B / δ)))
    simp only [max_lt_iff] at h
    exact ⟨A, h.1.1, h.1.2.le, h.2.1.le, (div_le_iff₀ hδ).mp h.2.2.le⟩
  let Q := ‖L.symm.toContinuousLinearMap‖ + 1
  have hQ : 0 < Q := by unfold Q; positivity
  obtain ⟨d, hd⟩ := exists_pow_lt_of_lt_one
    (show 0 < min ε (1/2) / (Q*A) by positivity) (show (2:ℝ)⁻¹ < 1 by norm_num)
  rw [inv_pow, lt_div_iff₀' (by positivity)] at hd
  let f g := A⁻¹ • L (F g)
  have eq g h : dist (L (F g)) (L (F h)) = A * dist (f g) (f h) := by
    rw [dist_eq_norm, dist_eq_norm]
    unfold f
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity), mul_inv_cancel_left₀ hA.ne']
  refine ⟨⟨_, f, (continuous_const (y := A⁻¹)).smul (L.continuous.comp hc), ?_, ?_, d, ?_⟩⟩
  · intro g i
    apply (norm_le_pi_norm (f g) i).trans
    unfold f
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hA, mul_one]
    exact (hB g trivial).trans h₁
  · intro g x
    apply le_of_mul_le_mul_left _ hA
    rw [← eq]
    rcases lt_or_ge ‖x‖ δ with hx | hx
    · calc
        _ ≤ P * dist (F g) (F (g * LieAlg.exp x)) :=
          by
          rw [dist_eq_norm, dist_eq_norm, ← map_sub]
          exact L.toContinuousLinearMap.le_opNorm _
        _ ≤ P * (2 * ‖x‖) :=
          mul_le_mul_of_nonneg_left (upper x hx g) (norm_nonneg _)
        _ ≤ A * ‖x‖ := by rw [← mul_assoc]; gcongr
    · apply (dist_le_norm_add_norm ..).trans
      apply (add_le_add (hB _ trivial) (hB _ trivial)).trans
      rw [← two_mul]
      exact h₃.trans (by gcongr)
  · intro n g h hfg
    have hlt : dist (F g) (F h) < min ε (1/2) * (2^n)⁻¹ := calc
      _ ≤ ‖L.symm.toContinuousLinearMap‖ * dist (L (F g)) (L (F h)) := by
        rw [dist_eq_norm, dist_eq_norm, ← map_sub]
        simpa using L.symm.toContinuousLinearMap.le_opNorm (L (F g - F h))
      _ ≤ Q * (A * (2^(d+n))⁻¹) := by
        rw [eq]
        gcongr
        exact le_add_of_nonneg_right zero_le_one
      _ < _ := by rw [pow_add, mul_inv, ← mul_assoc, ← mul_assoc]; gcongr
    have hinv : (2^n:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    obtain ⟨x, hx, he⟩ := lower g h (hlt.trans_le ((mul_le_of_le_one_right (by positivity)
      hinv).trans (min_le_left ..)))
    refine ⟨x, hx.trans ?_, he⟩
    have := hlt.trans_le (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity))
    linarith

open scoped Frobenius

private lemma exp_norm {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E] :
    ∀ᶠ x : E in 𝓝 0, dist (NormedSpace.exp x) 1 ≤ 2 * ‖x‖ ∧
      ‖x‖ ≤ 2 * dist (NormedSpace.exp x) 1 := by
  have h : HasFDerivAt NormedSpace.exp (1 : E →L[ℝ] E) 0 := hasFDerivAt_exp_zero
  filter_upwards [h.isLittleO.bound (show 0 < (1:ℝ)/2 by norm_num)] with x hx
  simp only [NormedSpace.exp_zero, sub_zero, one_apply_eq_self] at hx
  have := abs_le.mp ((abs_norm_sub_norm_le ..).trans hx)
  rw [dist_eq_norm]
  constructor <;> linarith [norm_nonneg x]

variable (G) in
public lemma coordinates : Nonempty (Coords G) := by
  obtain ⟨R, hd, hu⟩ := MatLie.exists_preferred G
  specialize hu (IsCompactLie.unitary_embedding G)
  have D (g h : G) : dist (R.ρ g) (R.ρ h) = dist (R.ρ (g⁻¹ * h)) 1 := by
    rw [dist_comm, dist_eq_norm, dist_eq_norm, ← Matrix.frobenius_norm_unitary_mul (hu g)
      (R.ρ (g⁻¹ * h) - 1), mul_sub, mul_one, ← map_mul, mul_inv_cancel_left]
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp (exp_norm (E := R.toEmb.Mat))
  have loc (x : LieAlg G) (hx : ‖x‖ < δ) :
      dist (R.ρ (LieAlg.exp x)) 1 ≤ 2 * ‖x‖ ∧ ‖x‖ ≤ 2 * dist (R.ρ (LieAlg.exp x)) 1 := by
    rw [R.exp_eq, ← hd]
    exact h (by rwa [dist_zero_right, hd])
  have hlow : ∀ᶠ g : G in 𝓝 1, ∃ x, ‖x‖ ≤ 2 * dist (R.ρ g) 1 ∧ LieAlg.exp x = g := by
    rw [← LieAlg.map_nhds_exp, eventually_map]
    exact Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun {x} hx =>
      ⟨x, (loc _ (by rwa [dist_zero_right] at hx)).2, rfl⟩⟩
  rw [R.embedding.isInducing.nhds_eq_comap, map_one, eventually_comap] at hlow
  obtain ⟨ε, hε, low⟩ := Metric.eventually_nhds_iff.mp hlow
  refine normalize R.embedding.continuous hδ hε ?_ ?_
  · intro x hx g
    rw [D, inv_mul_cancel_left]
    exact (loc _ hx).1
  · intro g k
    rw [D]
    exact fun hh => low hh _ rfl

end OAI.Analysis.Langlands.Energy.Cubing
