module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Window.Sine.Sine

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Window.Sine

open Real MeasureTheory Filter Set
open scoped Topology

private theorem right :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ H M : ℝ, 1 ≤ H → 0 ≤ M → ∀ g g' : ℝ → ℝ,
      (∀ t ∈ Icc 0 1, HasDerivAt g (g' t) t ∧ ‖g' t‖ ≤ M) →
      ContinuousOn g' (Icc 0 1) →
      ‖g 0 * (∫ t in (0:ℝ)..1, kernel H t) - (∫ t in (0:ℝ)..1, g t * kernel H t)‖ ≤
        B * M * (log (1+H) / H) := by
  obtain ⟨B,hB,k⟩ := tail
  refine ⟨B,hB,?_⟩
  intro H M hH hM g g' d c
  rw [← uIcc_of_le zero_le_one] at d c
  have kc := continuous_kernel H
  let v x := ∫ t in (1:ℝ)..x, kernel H t
  have vd x : HasDerivAt v (kernel H x) x :=
    intervalIntegral.integral_hasDerivAt_right (kc.intervalIntegrable ..)
      kc.stronglyMeasurable.stronglyMeasurableAtFilter kc.continuousAt
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun t ht => (d t ht).1) (fun x _ => vd x)
    c.intervalIntegrable (kc.intervalIntegrable ..), show v 1 = 0 by simp [v],
    mul_zero, show v 0 = -_ from intervalIntegral.integral_symm _ _, mul_neg, zero_sub, neg_neg,
    sub_sub_cancel]
  let f t := B*M*log (1+H*t) / H
  have pos {t} (ht : t ∈ uIcc 0 1) : 1+H*t ≠ 0 := by
    rw [uIcc_of_le zero_le_one] at ht; have := ht.1; positivity
  have ci : ContinuousOn (fun t => M*(B/(1+H*t))) (uIcc 0 1) :=
    continuousOn_const.mul (continuousOn_const.div (by fun_prop) (fun _ => pos))
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one (.of_forall ?_)
    ci.intervalIntegrable).trans ?_
  · intro t ht
    rw [norm_mul]
    exact mul_le_mul (d t (by rw [uIcc_of_le zero_le_one]; exact Ioc_subset_Icc_self ht)).2
      (by rw [show v t = -_ from intervalIntegral.integral_symm _ _, norm_neg]
          exact k H t hH ht.1.le ht.2) (norm_nonneg _) hM
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f) _ ci.intervalIntegrable]
    · simp [f,mul_div_assoc]
    · intro t ht
      have nh : H ≠ 0 := by positivity
      convert ((((hasDerivAt_id' t).const_mul H).const_add 1).log (pos ht)).const_mul
        (B*M) |>.div_const H using 1
      field_simp

public theorem ramp :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ H M : ℝ, 1 ≤ H → 0 ≤ M → ∀ g g' : ℝ → ℝ,
      (∀ t ∈ Icc (-1) 1, HasDerivAt g (g' t) t ∧ ‖g' t‖ ≤ M) →
      ContinuousOn g' (Icc (-1) 1) →
      ‖g 0 * total H - (∫ t in (-1:ℝ)..1, g t * kernel H t)‖ ≤
        B * M * (log (1+H) / H) := by
  obtain ⟨B,hB,k⟩ := right
  refine ⟨2*B,by positivity,?_⟩
  intro H M hH hM g g' d c
  specialize k H M hH hM
  have sub : Icc (0:ℝ) 1 ⊆ Icc (-1) 1 := Icc_subset_Icc (by norm_num) le_rfl
  have neg : MapsTo (fun t : ℝ => -t) (Icc 0 1) (Icc (-1) 1) :=
    fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hi := k _ _ (fun t ht => d t (sub ht)) (c.mono sub)
  have lo := k (fun t => g (-t)) (fun t => -g' (-t)) (fun t ht =>
    ⟨by simpa using! (d (-t) (neg ht)).1.comp t (hasDerivAt_neg t),
     (norm_neg _).le.trans (d _ (neg ht)).2⟩)
    ((c.comp continuousOn_id.neg neg).neg)
  have split (f : ℝ → ℝ) (cf : ContinuousOn f (Icc (-1) 1)) :
      (∫ t in (-1:ℝ)..1, f t) = (∫ t in (0:ℝ)..1, f (-t)) + (∫ t in (0:ℝ)..1, f t) := by
    rw [intervalIntegral.integral_comp_neg,neg_zero]
    exact (intervalIntegral.integral_add_adjacent_intervals
      ((cf.mono (Icc_subset_Icc le_rfl zero_le_one)).intervalIntegrable_of_Icc (by norm_num))
      ((cf.mono sub).intervalIntegrable_of_Icc zero_le_one)).symm
  have kc := (continuous_kernel H).continuousOn (s := Icc (-1) 1)
  have gc : ContinuousOn g (Icc (-1) 1) :=
    fun t ht => (d t ht).1.continuousAt.continuousWithinAt
  rw [total, split _ kc, split (fun t => g t * kernel H t) (gc.mul kc), mul_add, add_sub_add_comm]
  simp only [kernel_neg]
  rw [neg_zero] at lo
  exact ((norm_add_le ..).trans (add_le_add lo hi)).trans (le_of_eq (by ring))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Window.Sine
