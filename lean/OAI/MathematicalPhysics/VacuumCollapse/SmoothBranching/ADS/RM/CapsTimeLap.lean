module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpectralDefs

/-!
# Cutoff to the temporal region of phase space

Reusable symbol `timeLap` implementing the conic cutoff to a region where
temporal and spacetime frequency scales are comparable. Used as a spectral
multiplier (`lapOp`). See ADS XLocal.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open Micro Ultra
open scoped ContDiff

def timeLap (C t z : ℝ) : ℂ :=
  let d := (1 + t^2)^2
  let k := 3 * C^2
  Real.smoothTransition (2 * (1 + k^2) * d / (d + z^2) - 1)

private theorem timeLap_one {C t z : ℝ} (h : |z| ≤ 3 * C^2 * (1 + t^2)) :
    timeLap C t z = 1 := by
  dsimp [timeLap]
  rw [Real.smoothTransition.one_of_one_le, Complex.ofReal_one]
  rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
  have hz := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hz
  linear_combination 2 * hz

theorem timeLap_eq_one {C : ℝ} [Period] {p : CIdx} (h : lam p ≤ C * tlam p.1) :
    timeLap C (tau p.1) (slam p.2 ^ 2) = 1 := by
  apply timeLap_one
  rw [abs_of_nonneg (sq_nonneg _), ← tlam_sq, mul_assoc]
  exact (pow_le_pow_left₀ (slam_pos _).le ((slam_le_lam _).trans h) 2).trans <| by
    rw [mul_pow]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)

theorem timeLap_phase {p : V 4} {C : ℝ} (h : ‖p‖ ≤ C * |p 0|) :
    timeLap C (-p 0) (space p ⬝ᵥ space p) = 1 := by
  apply timeLap_one
  calc
    _ ≤ ∑ i : Fin 3, |space p i * space p i| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _i : Fin 3, (C * |p 0|)^2 := Finset.sum_le_sum fun i _ => by
      rw [abs_mul, ← sq]
      exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm p i.succ).trans h) 2
    _ = 3 * C^2 * (p 0)^2 := by simp [mul_pow, mul_assoc]
    _ ≤ _ := by rw [neg_sq]; gcongr; simp

theorem timeLap_supp (C : ℝ) : ∃ R : ℝ, ∀ [Period] (p : CIdx),
    timeLap C (tau p.1) (slam p.2 ^ 2) ≠ 0 → lam p ≤ R * tlam p.1 := by
  let r := 2 * (1 + (3 * C^2)^2)
  have hr : 0 ≤ r := by unfold r; positivity
  refine ⟨Real.sqrt (1 + Real.sqrt r), ?_⟩
  intro _ p h
  have hs : slam p.2 ^ 2 ≤ Real.sqrt r * tlam p.1 ^ 2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hr, tlam_sq]
    by_contra! hc
    apply h
    dsimp [timeLap]
    rw [Real.smoothTransition.zero_of_nonpos, Complex.ofReal_zero]
    rw [sub_nonpos, div_le_one (by positivity)]
    exact hc.le.trans (le_add_of_nonneg_left (sq_nonneg _))
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (tlam_pos _).le)
  rw [lam_sq, mul_pow, Real.sq_sqrt (by positivity), add_mul, one_mul]
  exact add_le_add (by rw [tlam_sq]; simp) hs

/-! ## Jet estimates by homogeneity

Restore the low-frequency scale as an extra variable. Normalize the
triple of frequencies and this scale to a compact annulus.
-/

private def belt : Set (ℝ × ℝ × ℝ) :=
  Metric.closedBall 0 1 ∩ {x | x.1^2 + x.2.1^2 + |x.2.2| = 1}

private theorem belt_compact : IsCompact belt :=
  (isCompact_closedBall _ _).inter_right (isClosed_eq (by fun_prop) continuous_const)

private def scaled (t z : ℝ) : ℝ × ℝ × ℝ :=
  (1 / lapSize t z, t / lapSize t z, z / lapSize t z ^ 2)

private theorem belt_scaled (t z : ℝ) : scaled t z ∈ belt := by
  have h : lapSize t z ^ 2 = 1 + t^2 + |z| := Real.sq_sqrt (by positivity)
  have h' : 0 < lapSize t z := by unfold lapSize; positivity
  let x := scaled t z
  have he : x.1^2 + x.2.1^2 + |x.2.2| = 1 := by
    dsimp [x, scaled]
    rw [div_pow, one_pow, div_pow, abs_div, abs_of_pos (pow_pos h' _),
      ← add_div, ← add_div, ← h, div_self (by positivity)]
  refine ⟨?_, he⟩
  change x ∈ Metric.closedBall 0 1
  simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
    max_le_iff]
  rw [← sq_le_one_iff_abs_le_one, ← sq_le_one_iff_abs_le_one]
  refine ⟨?_, ?_, ?_⟩ <;>
    linarith only [he, sq_nonneg x.1, sq_nonneg x.2.1, abs_nonneg x.2.2]

private def restored (C : ℝ) (x : ℝ × ℝ × ℝ) : ℂ :=
  let d := (x.1^2 + x.2.1^2)^2
  let k := 3 * C^2
  Real.smoothTransition (2 * (1 + k^2) * d / (d + x.2.2^2) - 1)

private theorem cd (C : ℝ) : ∀ x ∈ belt, ContDiffAt ℝ ∞ (restored C) x := by
  intro x hx
  have he : x.1^2 + x.2.1^2 + |x.2.2| = 1 := hx.2

  have hp : (x.1^2 + x.2.1^2)^2 + x.2.2^2 ≠ 0 := by
    by_cases hz : x.2.2 = 0
    · rw [hz, abs_zero, add_zero] at he
      rw [he]
      positivity
    · positivity
  unfold restored
  dsimp only
  apply Complex.ofRealCLM.contDiff.contDiffAt.comp
  apply Real.smoothTransition.contDiff.contDiffAt.comp
  fun_prop (disch := assumption)

private theorem scale (C t z : ℝ) (h : ℝ × ℝ) :
    timeLap C (t + lapSize t z * h.1) (z + lapSize t z ^ 2 * h.2) =
      restored C (scaled t z + (0, h)) := by
  have h' : 0 < lapSize t z := by unfold lapSize; positivity
  dsimp [timeLap, restored, scaled]
  rw [add_zero, div_add' _ _ _ h'.ne', div_add' _ _ _ (pow_pos h' 2).ne',
    mul_comm h.1, mul_comm h.2, div_pow, div_pow, one_pow, ← add_div, div_pow, div_pow, ← add_div,
    ← mul_div_assoc, div_div_div_cancel_right₀ (by positivity)]

theorem timeLap_symbol (C : ℝ) : LapSymbol .base 1 0 (timeLap C) := by
  intro t z
  simp only [Real.rpow_zero, mul_one, scale]
  have hi : AllJetAt .base 1 (fun h : ℝ × ℝ => ((0 : ℝ), h)) 0 :=
    .prodMk .zero (.id (.const _))
  refine hi.comp_left (g := fun x => restored C (scaled t z + x)) ?_
  apply AllJetAt.comp_add_left
  exact AllJetAt.of_compact belt_compact (cd C) (.of_forall fun {_} => by
    change scaled t z + 0 ∈ belt
    rw [add_zero]
    exact belt_scaled ..)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
