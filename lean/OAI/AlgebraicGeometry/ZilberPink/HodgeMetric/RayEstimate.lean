module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Angles
public import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# Logarithmic disk tolls on a ray

In log coordinates, take disks avoiding the finitely many punctures.
Integrate the reciprocal radius via an upper bound primitive. This way,
we pay only logarithmic-in-depth total cost regardless how the
punctures cluster.

 Related techniques e.g.
OAI.NumberTheory.Transcendence.IteratedPeriods.Trip.Probe (exp disks with separated
punctures), PeriodBounds.SurfaceMetric.KeelDepth (area).
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

namespace Trail
open Real Set Metric

private lemma rt (x : ℝ) : √(1 + x^2) ≤ 1 + |x| :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_abs x,abs_nonneg x]⟩

private lemma amount (L v : ℝ) (hv : v ∈ Icc (-L) 0) :
    arsinh (0-v) - arsinh (-L-v) ≤ 2 * log (2*L+1) := by
  obtain ⟨h,g⟩ := hv
  have Lp : 0 ≤ L := by linarith
  have k : arsinh L ≤ log (2*L+1) := by
    rw [← exp_le_exp, exp_arsinh, exp_log (by positivity)]
    linarith [rt L, abs_of_nonneg Lp]
  have lo : -arsinh L ≤ arsinh (-L-v) := by rw [← arsinh_neg,arsinh_le_arsinh]; linarith
  have hi : arsinh (0-v) ≤ arsinh L := arsinh_le_arsinh.mpr (by linarith)
  linarith

theorem Away.toll {s c a} (h : Away s c a) {n} (hn : s.card ≤ n)
    {L : ℝ} (hL : 1 ≤ L) :
    ∃ p : ℝ → ℝ,
      p 0 - p (-L) ≤ ((n:ℝ)+1) * ((c+1) * (2 * log (2*L+1))) ∧
      ∀ x ∈ Icc (-L) 0, ∃ d, 0 < d ∧ HasDerivAt p d x ∧
        ∀ z ∈ ball (x:ℂ) d⁻¹, Complex.exp z * a ∉ s := by
  classical
  have cp : 0 < c := zero_lt_one.trans_le h.one
  have L0 : -L ≤ 0 := by linarith
  let S := insert (0:ℂ) s
  let v (ζ : ℂ) := projIcc _ _ L0 (log ‖ζ/a‖)
  refine ⟨fun x => ∑ ζ ∈ S, (c+1)*arsinh (x - v ζ),?_,?_⟩
  · rw [← Finset.sum_sub_distrib]
    apply (Finset.sum_le_card_nsmul S _ _ (fun ζ _ => by
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (amount _ _ (v ζ).prop) (show 0 ≤ c+1 by positivity))).trans
    rw [nsmul_eq_mul]
    have : 0 ≤ log (2 * L + 1) := log_nonneg (by linarith)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hn 1)
  intro x hx
  let D (ζ : ℂ) := (c+1) / √(1+(x-v ζ)^2)
  let d := ∑ ζ ∈ S, D ζ
  have dp : 0 < d := Finset.sum_pos (by unfold D; intros; positivity) (by simp [S])

  refine ⟨d,dp,HasDerivAt.fun_sum (fun ζ _ => ?_),?_⟩
  · simpa only [D,smul_eq_mul,mul_one,div_eq_mul_inv] using
      (((hasDerivAt_id' x).sub_const (v ζ : ℝ)).arsinh.const_mul (c+1))
  intro z hz bad
  let ζ := Complex.exp z * a
  have hx' : |x - v ζ| ≤ ‖z-(x:ℂ)‖ := by
    have p := (LipschitzWith.projIcc L0).dist_le_mul x (log ‖ζ/a‖)
    rw [Subtype.dist_eq, Set.projIcc_of_mem _ hx] at p
    have g : log ‖ζ/a‖ = z.re := by rw [mul_div_cancel_right₀ _ h.ne, Complex.norm_exp, log_exp]
    have e : dist x (log ‖ζ/a‖) ≤ ‖z-(x:ℂ)‖ := by
      rw [g]
      simpa [Real.dist_eq,abs_sub_comm] using Complex.abs_re_le_norm (z-(x:ℂ))
    simpa [v,Real.dist_eq] using (p.trans (by simpa using e))
  have hy : 1 ≤ c*‖z-(x:ℂ)‖ := (h.exp_im bad _ rfl).trans
    (mul_le_mul_of_nonneg_left (by simpa using Complex.abs_im_le_norm (z-(x:ℂ))) cp.le)
  apply (mem_ball.mp hz).not_ge
  have one : D ζ ≤ d := Finset.single_le_sum (by unfold D; intros; positivity)
    (Finset.mem_insert_of_mem bad)
  rw [dist_eq_norm]
  apply (inv_anti₀ (by unfold D; positivity) one).trans
  unfold D
  rw [inv_div,div_le_iff₀ (by positivity)]
  exact (rt _).trans (by linarith)

end Trail
end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
