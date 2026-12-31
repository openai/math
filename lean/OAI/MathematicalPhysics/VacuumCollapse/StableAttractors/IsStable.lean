module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveSpectralDefs
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecificLimits.Normed

-- internal

/-!
# Power stability
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.IsStable

set_option autoImplicit false

noncomputable section

open Filter
open scoped Topology

variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {A : E →L[𝕜] E}

theorem exp_bound (h : IsStable A) :
    ∃ (r C : ℝ), 0 < r ∧ r < 1 ∧ 0 < C ∧ ∀ n : ℕ, ‖A ^ n‖ ≤ C * r ^ n := /-impl-/ by
  obtain ⟨m, hm⟩ := h
  have hpow : ∀ᶠ r : ℝ in 𝓝 1, ‖A ^ m‖ < r ^ m :=
    ((continuous_id.pow m).tendsto (1 : ℝ)).eventually
      (eventually_gt_nhds (hm.trans_eq (one_pow m).symm))
  obtain ⟨r, hr₁, hr, hAr⟩ :=
    ((frequently_lt_nhds (1 : ℝ)).and_eventually
      ((eventually_gt_nhds zero_lt_one).and hpow)).exists
  obtain ⟨C, hC⟩ := ((Set.finite_Iio m).image fun n => ‖A ^ n‖ / r ^ n).bddAbove
  refine ⟨r, max 1 C, hr, hr₁, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun n => ?_⟩
  rcases m.eq_zero_or_pos with rfl | hm'
  · have hz : ‖A ^ n‖ ≤ ‖A ^ n‖ * ‖A ^ 0‖ := by
      nth_rw 1 [← Nat.add_zero n]
      rw [pow_add]
      exact norm_mul_le _ _
    have hn : ‖A ^ n‖ ≤ 0 := le_of_not_gt fun hn => (mul_lt_of_lt_one_right hn hm).not_ge hz
    exact hn.trans (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (pow_nonneg hr.le _))
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases lt_or_ge n m with hn | hn
    · exact (div_le_iff₀ (pow_pos hr _)).mp ((hC ⟨n, hn, rfl⟩).trans (le_max_right _ _))
    · rw [← Nat.sub_add_cancel hn, pow_add, pow_add, ← mul_assoc]
      have ih' := ih (n - m) (Nat.sub_lt (hm'.trans_le hn) hm')
      exact (norm_mul_le _ _).trans
        (mul_le_mul ih' hAr.le (norm_nonneg _) ((norm_nonneg _).trans ih'))

theorem tendsto (h : IsStable A) : Tendsto (fun n : ℕ => A ^ n) atTop (𝓝 0) := /-impl-/ by
  obtain ⟨r, C, hr, hr₁, _, hb⟩ := h.exp_bound
  apply squeeze_zero_norm hb
  simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr₁).const_mul C

theorem no_eigen (h : IsStable A) {z : 𝕜} (hz : 1 ≤ ‖z‖) {x : E}
    (hx : A x = z • x) : x = 0 := /-impl-/ by
  by_contra hx'
  obtain ⟨n, hn⟩ := h
  have he (k : ℕ) : (A ^ k) x = z ^ k • x := by
    induction k with
    | zero => rw [pow_zero, pow_zero, one_smul]; rfl
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hx, smul_smul, pow_succ]
  have hb := (A ^ n).le_opNorm x
  rw [he, norm_smul, norm_pow] at hb
  exact hb.not_gt (mul_lt_mul_of_pos_right (hn.trans_le (one_le_pow₀ hz)) (norm_pos_iff.mpr hx'))

theorem fixed_eq_zero (h : IsStable A) {x : E} (hx : A x = x) : x = 0 := /-impl-/ by
  exact h.no_eigen (z := 1) (le_of_eq norm_one.symm) (hx.trans (one_smul _ _).symm)

theorem eventually (h : IsStable A) : ∀ᶠ C in 𝓝 A, IsStable C := /-impl-/ by
  obtain ⟨m, hm⟩ := h
  exact (((continuous_id.pow m).norm.tendsto A).eventually (eventually_lt_nhds hm)).mono
    fun _ hC => ⟨m, hC⟩

theorem pow (h : IsStable A) {n : ℕ} (hn : 0 < n) : IsStable (A ^ n) := /-impl-/ by
  obtain ⟨m, hm⟩ := h
  refine ⟨m, ?_⟩
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  exact (norm_pow_le' _ hn).trans_lt (pow_lt_one₀ (norm_nonneg _) hm hn.ne')

theorem of_pow {n : ℕ} (h : IsStable (A ^ n)) : IsStable A := /-impl-/ by
  obtain ⟨m, hm⟩ := h
  exact ⟨n * m, by rwa [pow_mul]⟩

theorem isUnit_one_sub [CompleteSpace E] (h : IsStable A) : IsUnit (1 - A) := /-impl-/ by
  obtain ⟨r, C, hr, hr₁, _, hb⟩ := h.exp_bound
  have hs : Summable (fun n : ℕ => A ^ n) :=
    ((summable_geometric_of_lt_one hr.le hr₁).mul_left C).of_norm_bounded hb
  exact ⟨⟨_, _, hs.one_sub_mul_tsum_pow, hs.tsum_pow_mul_one_sub⟩, rfl⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.IsStable
