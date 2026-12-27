module

import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.Exp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Fan.Strip
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.DecayExp

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour

open MeasureTheory Complex Filter Set Fan
open scoped Real Topology

open FP

private lemma tail {f : ℝ → ℂ} {B : ℝ} (hc : Continuous f)
    (hb : ∀ t, ‖f t‖ ≤ Real.exp (B-2*|t|))
    (n : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr' : B+(n+1) ≤ r) :
    ‖(∫ t in -r..r, f t) - ∫ t, f t‖ ≤ ulp n := by
  have decay_int : Integrable (fun v : ℝ => Real.exp (-|v|)) := by
    simpa using BSD.P1.integrable_exp_neg_abs zero_lt_one
  have decay : (∫ v : ℝ, Real.exp (-|v|)) = 2 := by
    simpa using BSD.P1.integral_exp_neg_abs zero_lt_one
  have hi : Integrable f := by
    refine (decay_int.const_mul (Real.exp B)).mono' hc.aestronglyMeasurable
      (ae_of_all _ fun t => (hb t).trans ?_)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [abs_nonneg t])
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc,
    ← integral_sub (hi.indicator measurableSet_Ioc) hi]
  refine (norm_integral_le_of_norm_le (decay_int.const_mul (ulp (n+1)))
    (ae_of_all _ fun t => ?_)).trans ?_
  · by_cases ht : t ∈ Ioc (-r) r
    · rw [indicator_of_mem ht, sub_self, norm_zero]
      exact mul_nonneg (ulp_pos _).le (Real.exp_pos _).le
    have ht' : r ≤ |t| := le_of_not_gt (fun h => ht ⟨(abs_lt.mp h).1,(abs_lt.mp h).2.le⟩)
    rw [indicator_of_notMem ht, zero_sub, norm_neg]
    refine (hb t).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (exp_neg_le_ulp _) (Real.exp_pos _).le))
    rw [← Real.exp_add, Real.exp_le_exp]; push_cast; linarith
  · rw [integral_const_mul, decay, ulp_succ]; exact le_of_eq (by ring)

theorem wide {α : Type} [Code α] {g : α → ℂ → ℂ}
    (he : ReadAxis g) {b : α → ℕ} (hb : F b)
    (hd : ∀ x z, |z.im| ≤ 1/2 → DifferentiableAt ℂ (g x) z ∧
      ‖g x z‖ ≤ Real.exp (b x - 2*|z.re|)) :
    AC (fun x => ∫ t : ℝ, g x t) := by
  let r (x : α × ℕ) := b x.1 + (x.2 + 1)
  have hr : F r := by unfold r; with_reducible_and_instances fun_prop
  have ha : AR (fun x => 2*r x) := by with_reducible_and_instances fun_prop
  have hi := quad_strip (g := fun x : α × ℕ => g x.1) (fun ha ht => he ha.fst ht)
    (hb.comp F.ident.fst)
    (fun x z hz => ⟨(hd _ _ hz).1, (hd _ _ hz).2.trans
      (Real.exp_le_exp.mpr (sub_le_self _ (by positivity)))⟩)
    (c := fun x => -(r x:ℝ)) (by fun_prop) ha
    ⟨fun x => 2*r x, by fun_prop, fun _ => by simp [abs_mul]⟩
  apply AF.limit (ha.smul hi)
  intro x n
  rw [intervalIntegral.smul_integral_comp_mul_add (fun t => g x t),
    mul_zero, zero_add, mul_one, show ∀ t : ℝ, 2*t + -t = t by intro; ring]
  refine tail (B := b x) ?_ (fun t => by simpa using (hd x t (by simp)).2) n
    (by positivity) (by simp [r])
  exact continuous_iff_continuousAt.mpr (fun t =>
    (hd x t (by simp)).1.continuousAt.comp continuous_ofReal.continuousAt)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour
