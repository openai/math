module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Defs

/-!
# Compactness and hyperbolicity

Uniform lower bounds for the quadratic form on a compact coordinate region
(or parameter family), and openness of the positivity condition.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false

open Set Filter
open scoped Topology

lemma WP.quad_smul (p : WP) (r : ℝ) (ξ : X 3) :
    p.quad (r • ξ) = r ^ 2 * p.quad ξ := by
  simp only [WP.quad, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

lemma WP.quad_zero (p : WP) : p.quad 0 = 0 := by simp [WP.quad]

lemma WP.continuous_quad : Continuous fun y : WP × X 3 => y.1.quad y.2 := by
  unfold WP.quad WP.a WP.c WP.d
  fun_prop

lemma WP.quad_pos_of_bound {M : ℝ} {p : WP} (hM : 0 < M)
    (h : ∀ ξ, ‖ξ‖ ^ 2 ≤ M * p.quad ξ) (ξ : X 3) (hξ : ξ ≠ 0) : 0 < p.quad ξ :=
  pos_of_mul_pos_right ((sq_pos_of_pos (norm_pos_iff.mpr hξ)).trans_le (h ξ)) hM.le

lemma WP.Good.quad_nonneg {p : WP} (hp : p.Good) (ξ : X 3) : 0 ≤ p.quad ξ := by
  by_cases h : ξ = 0
  · exact h ▸ p.quad_zero.ge
  exact (hp.2 ξ h).le

/-- Quantitative positivity on a neighborhood (no symmetry needed). -/
theorem exists_quad_bound_open {s : Set WP} (hc : IsCompact s)
    (hp : ∀ p ∈ s, ∀ ξ ≠ 0, 0 < p.quad ξ) :
    ∃ u, IsOpen u ∧ s ⊆ u ∧ ∃ M ≥ 1, ∀ p ∈ u, ∀ ξ, ‖ξ‖ ^ 2 ≤ M * p.quad ξ := by
  have cs := isCompact_sphere (0 : X 3) 1
  obtain ⟨a, ha, h⟩ := (hc.prod cs).exists_forall_le' (a := 0)
    WP.continuous_quad.continuousOn fun y hy =>
      hp _ hy.1 _ (norm_pos_iff.mp
        (by rw [mem_sphere_zero_iff_norm.mp hy.2]; exact zero_lt_one))
  obtain ⟨b, hb, hba⟩ := exists_between (show 0 < min a 1 from lt_min ha zero_lt_one)
  obtain ⟨u, v, hu, _, hsu, hv, hpos⟩ := generalized_tube_lemma hc cs
    (isOpen_lt (continuous_const (y := b)) WP.continuous_quad)
    (fun y hy => (hba.trans_le (min_le_left ..)).trans_le (h y hy))
  refine ⟨u, hu, hsu, b⁻¹, (one_le_inv₀ hb).mpr ?_, ?_⟩
  · exact hba.le.trans (min_le_right ..)
  intro p hpu ξ
  by_cases hξ : ξ = 0
  · simp [hξ, WP.quad_zero]
  have np := norm_pos_iff.mpr hξ
  have m : ‖ξ‖⁻¹ • ξ ∈ v :=
    hv (mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hξ))
  have hm : b < p.quad (‖ξ‖⁻¹ • ξ) := @hpos (p, _) ⟨hpu, m⟩
  rw [WP.quad_smul, inv_pow] at hm
  rw [le_inv_mul_iff₀ hb, mul_comm b]
  exact (le_inv_mul_iff₀ (sq_pos_of_pos np)).mp hm.le

theorem exists_quad_bound {s : Set WP} (hc : IsCompact s)
    (hp : ∀ p ∈ s, p.Good) :
    ∃ M ≥ 1, ∀ p ∈ s, ∀ ξ, ‖ξ‖ ^ 2 ≤ M * p.quad ξ := by
  obtain ⟨_, _, hu, M, hM, h⟩ := exists_quad_bound_open hc fun p h => (hp p h).2
  exact ⟨M, hM, fun p hp => h p (hu hp)⟩

theorem WP.quad_open : IsOpen {p : WP | ∀ ξ ≠ 0, 0 < p.quad ξ} := by
  refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
  obtain ⟨u, hu, hpu, M, hM, h⟩ := exists_quad_bound_open
    (isCompact_singleton (x := p)) (by rintro _ rfl; exact hp)
  exact mem_of_superset (hu.mem_nhds (hpu rfl))
    (fun q hq => WP.quad_pos_of_bound (zero_lt_one.trans_le hM) (h q hq))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
