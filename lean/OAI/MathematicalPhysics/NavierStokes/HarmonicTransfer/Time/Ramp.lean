module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rate
public import OAI.Analysis.AsymptoticField.Step
public import OAI.Analysis.AsymptoticField.DirectionalJets

/-!
# Transition ramps

`Time.ramp a` switches on from `a - T/4` to `a`.
`Time.alpha` switches on from `-T - rise` to `-T` (charge startup).
-/

open OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Time

open Analysis.AsymptoticField Set
open scoped FastNormed FastCol FastPack

variable [Scale] {a t s : 𝓡}

/-! ## Field realization -/

section
variable (a d : 𝓡) (h : ‖K‖⁻¹ ≤ ‖d‖)

private def switch : TrigonometricField timeTile :=
  .of (fun t => cramp a d t)
    ⟨(cramp.reg _ _).ofReal.mono (subset_univ _), 1, fun _ _ => (cramp.jetNorm h).ofReal⟩

private theorem switch_apply (ht : t ∈ timeTile.dom) :
    switch a d h t = (cramp a d t : 𝓒) :=
  TrigonometricField.of_apply _ _ ht

private theorem star_switch : star (switch a d h) = switch a d h := by
  ext t ht
  rw [TrigonometricField.star_apply, switch_apply _ _ _ ht, star_ofReal]

private theorem norm_switch : ‖switch a d h‖ ≤ 1 := by
  refine TrigonometricField.norm_le fun t ht => ?_
  rw [switch_apply _ _ _ ht]
  exact (cramp.jetNorm h).ofReal.norm

private theorem rate_switch : TrigonometricField.Rate 1 (fun _ => ‖d‖⁻¹) (switch a d h) := by
  refine ⟨1, fun t ht => ?_⟩
  have eq (s : 𝓡) : (0 : 𝓡) + s • (1 : 𝓡) = s := by simp
  rw [← eq t]
  apply (TrigonometricField.rateAt_iff_cjet_line (inv_pos.mpr (cap_pos.trans_le h)) (by rwa [eq])).mpr
  simp only [eq, inv_inv]
  refine (cramp.jetNorm (a := a) le_rfl).ofReal.congr ?_
  filter_upwards [timeTile.isOpen.mem_nhds ht] using fun _ hu => switch_apply _ _ _ hu
end

/-! ## Slab-scale ramps -/

private theorem width_pos : 0 < emissionTimescale / 4 := div_pos (cpowN_pos _) (by norm_num)

private theorem width_norm : ‖(emissionTimescale / 4)‖ =
    ‖emissionTimescale‖ := by rw [norm_div, norm_ofNat_col, div_one]

def step (a : 𝓡) := cramp (a - emissionTimescale / 4) (emissionTimescale / 4)

theorem regular_step (a : 𝓡) : Regular (step a) := cramp.reg _ _

theorem step_zero (h : t ≤ a - emissionTimescale / 4) : step a t = 0 :=
  cramp.left width_pos h

theorem step_one (h : a ≤ t) : step a t = 1 :=
  cramp.right width_pos ((sub_add_cancel ..).trans_le h)

theorem jet_step (a t : 𝓡) : JetBound {v | ‖v‖ ≤ ‖emissionTimescale‖} (step a) t 1 :=
  cramp.jetNorm width_norm.ge

@[no_expose] def ramp (a : 𝓡) : TrigonometricField timeTile :=
  switch (a - emissionTimescale / 4) (emissionTimescale / 4)
    (cap_le.trans (radius_lt.le.trans width_norm.ge))

theorem ramp_apply (a : 𝓡) (ht : t ∈ timeTile.dom) : ramp a t = (step a t : 𝓒) :=
  switch_apply _ _ _ ht

theorem star_ramp (a : 𝓡) : star (ramp a) = ramp a := star_switch ..

theorem norm_ramp (a : 𝓡) : ‖ramp a‖ ≤ 1 := norm_switch ..

theorem rate_ramp (a : 𝓡) : TrigonometricField.Rate 1 (fun _ => ‖emissionTimescale‖⁻¹) (ramp a) := by
  rw [← width_norm]
  exact rate_switch ..

theorem ramp_zero (ht : t ∈ timeTile.dom) (h : t ≤ a - emissionTimescale / 4) : ramp a t = 0 := by
  rw [ramp_apply _ ht, step_zero h, map_zero]

theorem ramp_one (ht : t ∈ timeTile.dom) (h : a ≤ t) : ramp a t = 1 := by
  rw [ramp_apply _ ht, step_one h, map_one]

theorem ramp_early (ht : t ∈ timeTile.dom) (ha : ¬Early a) (h : Early t) : ramp a t = 0 := by
  refine ramp_zero ht (le_of_not_gt (fun hh => ha <| h.shift_le ?_))
  exact (sub_le_comm.mp hh.le).trans (div_le_self (cpowN_pos _).le (by norm_num))

theorem not_early_neg_nat (n : ℕ) : ¬Early (-(n * emissionTimescale)) := by
  intro h
  apply (h.lt 1).not_ge
  rw [pow_one]
  exact neg_le_neg (mul_le_mul_of_nonneg_right (natCast_lt_clogN n).le (cpowN_pos _).le)

theorem not_early₁ : ¬Early (-emissionTimescale) := fun h => lt_irrefl _ h.lt_neg
theorem not_early₂ : ¬Early (-(2 * emissionTimescale)) := by simpa using not_early_neg_nat 2
theorem not_early₃ : ¬Early (-(3 * emissionTimescale)) := by simpa using not_early_neg_nat 3

/-!
## Charge startup

Paper II A.7.3, A.9. For tracks with nonzero charge, switch on over
a shorter time than the main ramp; useful for the later trajectory
bounds through the transition.
-/

/-- Time scale of the charged-wave startup. -/
abbrev rise := emissionTimescale / J ^ 10

private lemma power_pos : 0 < J ^ 10 := pow_pos (cpowN_pos _) _

lemma rise_pos : 0 < rise := div_pos (cpowN_pos _) power_pos
lemma norm_rise_pos : 0 < ‖rise‖ := norm_pos_iff.mpr rise_pos.ne'

lemma norm_rise : ‖rise‖ = Real.exp (1 - 10 * Ex.g) := by
  rw [norm_div, norm_cpowN, norm_pow, norm_cpowN, ← Real.exp_nat_mul, ← Real.exp_sub]
  norm_num [Ex.T, Ex.J]

lemma rise_rate : ‖rise‖⁻¹ ≤ ‖sig‖ := by
  rw [norm_rise, ← Real.exp_neg, norm_cpowN, Real.exp_le_exp]
  norm_num [Ex.sig, Ex.g]

def alphaStep := cramp (-emissionTimescale - rise) rise

lemma regular_alphaStep : Regular alphaStep := cramp.reg _ _

lemma alphaStep_zero (h : t ≤ -emissionTimescale - rise) : alphaStep t = 0 :=
  cramp.left rise_pos h

lemma alphaStep_one (h : -emissionTimescale ≤ t) : alphaStep t = 1 :=
  cramp.right rise_pos ((sub_add_cancel ..).trans_le h)

lemma alphaStep_nonneg (t) : 0 ≤ alphaStep t := cstep_nonneg _

lemma alphaStep_norm (t) : ‖alphaStep t‖ ≤ 1 := (cramp.jetNorm le_rfl).norm

lemma alphaStep_norm_mono : Monotone (fun t => ‖alphaStep t‖) :=
  fun _ _ h => norm_mono (alphaStep_nonneg _) (cramp.monotone rise_pos.le h)

lemma jet_alphaStep (t) :
    JetBound {v | ‖v‖ ≤ ‖rise‖} alphaStep t ‖alphaStep t‖ :=
  cramp.jetNorm_rel le_rfl

lemma alphaStep_norm_eq (h : ‖t - s‖ < ‖rise‖) : ‖alphaStep t‖ = ‖alphaStep s‖ :=
  Regular.norm_eq_of_cjet regular_alphaStep jet_alphaStep h

@[no_expose] def alpha : TrigonometricField timeTile :=
  switch (-emissionTimescale - rise) rise (by
    rw [norm_cpowN, ← Real.exp_neg, norm_rise, Real.exp_le_exp]
    norm_num [Ex.K, Ex.g])

lemma alpha_apply (ht : t ∈ timeTile.dom) : alpha t = (alphaStep t : 𝓒) :=
  switch_apply _ _ _ ht

lemma alpha_zero (ht : t ∈ timeTile.dom) (h : t ≤ -emissionTimescale - rise) : alpha t = 0 := by
  rw [alpha_apply ht, alphaStep_zero h, map_zero]

lemma alpha_one (ht : t ∈ timeTile.dom) (h : -emissionTimescale ≤ t) : alpha t = 1 := by
  rw [alpha_apply ht, alphaStep_one h, map_one]

lemma star_alpha : star alpha = alpha := star_switch ..

lemma norm_alpha : ‖alpha‖ ≤ 1 := norm_switch ..

lemma rate_alpha : TrigonometricField.Rate 1 (fun _ => ‖rise‖⁻¹) alpha := rate_switch ..

end HarmonicTransfer.Time

end

end OAI.MathematicalPhysics.NavierStokes
