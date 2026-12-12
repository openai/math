module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreData

/-!
# Pulling back the Legendre equation along an analytic germ

The poles are at most simple and the residues are nilpotent.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreFamily

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Matrix

open Filter
open scoped _root_.Topology Matrix.Norms.Operator

def den (c : ℂ) := c * (c^2 - 1)

lemma den_coord {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] (s : (line E).H.Mark) :
    den (coord s) ≠ 0 :=
  mul_ne_zero (good s).1 (sub_ne_zero.mpr (good s).2)

lemma num_ne (c) : num c ≠ 0 := fun h =>
  absurd (congrArg (fun m => m 1 0) h) (show (-1:ℂ) ≠ 0 by simp)

lemma num_sq {c} (h : den c = 0) : num c * num c = 0 := by
  -- diag = (4c⁴−4c²+1−c⁴+c²−1)/9
  unfold den at h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [num, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | ring1 | linear_combination c/3 * h

lemma num_diff (z : ℂ) : DifferentiableAt ℂ num z := by
  change DifferentiableAt ℂ (fun t i j => num t i j) z
  refine differentiableAt_pi.mpr fun i => differentiableAt_pi.mpr fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [num] <;> fun_prop

private lemma scalar {t : ℂ → ℂ} (ht : AnalyticAt ℂ t 0)
    (freq : ∃ᶠ w in 𝓝 0, den (t w) ≠ 0) :
    ∃ a : ℂ → ℂ, AnalyticAt ℂ a 0 ∧ (a 0 ≠ 0 ↔ den (t 0) = 0) ∧
      ∀ᶠ w in 𝓝 0, w * deriv t w = a w * den (t w) := by
  rcases ne_or_eq (den (t 0)) 0 with h | h
  · have d : AnalyticAt ℂ (fun w => den (t w)) 0 :=
      ht.mul ((ht.pow _).sub analyticAt_const)
    refine ⟨_, (analyticAt_id.mul ht.deriv).div d h, by simp [h], ?_⟩
    filter_upwards [d.continuousAt.eventually_ne h] with w hw
    exact (div_mul_cancel₀ _ hw).symm

  let c := t 0
  let d w := t w ^ 2 + t w * c + c ^ 2 - 1
  have ad : AnalyticAt ℂ d 0 :=
    (((ht.pow _).add (ht.mul analyticAt_const)).add analyticAt_const).sub analyticAt_const
  have d0 : d 0 ≠ 0 := by
    unfold d c
    rcases mul_eq_zero.mp h with e|e
    · simp [e]
    · rw [← sq, sub_eq_zero.mp e]; norm_num
  have fact (w) : den (t w) = (t w - c) * d w := by
    unfold den at *
    unfold d c
    linear_combination h

  have atc : AnalyticAt ℂ (fun w => t w - c) 0 := ht.sub analyticAt_const
  obtain ⟨n,u,au,u0,eu⟩ := atc.exists_eventuallyEq_pow_smul_nonzero_iff.mpr (by
    intro hz
    obtain ⟨w,hn,he⟩ := (freq.and_eventually hz).exists
    exact hn ((congrArg den (sub_eq_zero.mp he)).trans h))
  simp only [sub_zero,smul_eq_mul] at eu
  cases n with
  | zero => simpa [c, u0, Ne.symm u0] using eu.self_of_nhds
  | succ n =>
    let k := n+1
    refine ⟨fun w => ((k:ℂ) + w * deriv u w / u w) / d w,
      (analyticAt_const.add ((analyticAt_id.mul au.deriv).div au u0)).div ad d0,
      ?_, ?_⟩
    · rw [iff_true_intro h, iff_true]
      simp only [zero_mul, zero_div, add_zero]
      exact div_ne_zero (by unfold k; exact_mod_cast n.succ_ne_zero) d0
    filter_upwards [ad.continuousAt.eventually_ne d0, au.continuousAt.eventually_ne u0,
      eventually_eventually_nhds.mpr eu, au.eventually_analyticAt]
        with w dw uw ew aw
    have D := ((hasDerivAt_pow k w).mul aw.differentiableAt.hasDerivAt).add_const c
    rw [(D.congr_of_eventuallyEq (f₁ := t)
        (ew.mono fun _ e => sub_eq_iff_eq_add.mp e)).deriv, fact, ew.self_of_nhds]
    field_simp
    simp only [k, pow_succ, Nat.add_sub_cancel]
    ring

lemma pull_euler {t : ℂ → ℂ} (ht : AnalyticAt ℂ t 0)
    (freq : ∃ᶠ w in 𝓝 0, den (t w) ≠ 0) :
    ∃ A : ℂ → Sq, (∀ᶠ w in 𝓝 0, DifferentiableAt ℂ A w) ∧
      A 0 * A 0 = 0 ∧ (A 0 ≠ 0 ↔ den (t 0) = 0) ∧
      ∀ᶠ w in 𝓝 0, den (t w) ≠ 0 → (w * deriv t w) • ode (t w) = A w := by
  obtain ⟨a,aa,h0,e⟩ := scalar ht freq
  refine ⟨fun w => a w • num (t w), ?_, ?_, ?_, ?_⟩
  · filter_upwards [aa.eventually_analyticAt, ht.eventually_analyticAt] with w aw hw
    exact aw.differentiableAt.smul ((num_diff _).comp w hw.differentiableAt)
  · rcases eq_or_ne (a 0) 0 with h|h
    · simp [h]
    · rw [Matrix.smul_mul, Matrix.mul_smul, num_sq (h0.mp h), smul_zero, smul_zero]
  · rw [← h0, Ne, smul_eq_zero, or_iff_left (num_ne _)]
  · filter_upwards [e] with w hw
    intro hn
    change _ • ((den (t w))⁻¹ • _) = _
    rw [hw, smul_smul, mul_inv_cancel_right₀ hn]

end OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreFamily
