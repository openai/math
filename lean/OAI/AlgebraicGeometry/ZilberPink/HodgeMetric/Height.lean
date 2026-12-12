module

import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Displacement
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.PolarEquations
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.ExactOrbit
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.TemperedBases
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.GaugeSize

/-!
# The polar witness at a height
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

namespace GermGeometry

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {n : Type} [DecidableEq n] [Fintype n]

open OAI.NumberTheory.Transcendence.MumfordTate.Spec

lemma bounded_loom {F : Filtration n} {L} (h : FlagInterpolation.Fits L F) :
    ∃ (A : GL n ℂ) (d : n → ℤ), loom A d = F ∧ both A ≤ 1 := by
  obtain ⟨d,Q,s,e,b⟩ := h.unitary
  obtain ⟨A,rfl⟩ := s.unit
  refine ⟨A,d,s.eq,max_le ((Matrix.norm_le_iff zero_le_one).mpr b) ?_⟩
  rw [show A⁻¹.val = A.valᴴ by simpa using e]
  refine (Matrix.norm_le_iff zero_le_one).mpr fun i j => ?_
  rw [conjTranspose_apply,norm_star]
  exact b _ _

private lemma error_bound (g : GL n ℂ) {y : ℝ} (hy : 4 * (Fintype.card n:ℝ) ≤ y)
    (hg : ‖g.val - 1‖ ≤ Real.exp (-y/2)) :
    both g ≤ 2 := by
  have small : Real.exp (-y/2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  refine max_le ?_ ?_
  · linarith [norm_sub_norm_le g.val 1,debit_one (n := n)]
  · rw [show g⁻¹.val = g.val⁻¹ by simp]
    refine (wink_near _ ((mul_le_mul_of_nonneg_left hg (by positivity)).trans ?_)).2
    rw [neg_div,Real.exp_neg,mul_inv_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (y/2)]

variable {p : NearOrbitData (n := n)} {m : ℕ} {H : Groups.MHS n} {k : ℝ}
variable {A : GL n ℂ} {d : n → ℤ}

lemma at_height (h : p.Good m H k) (a : loom A d = H.F)
    {y : ℝ} (hy : 4*m ≤ y) (ky : k ≤ y) :
    ∃ g S : GL n ℂ,
      ‖g.val - 1‖ ≤ Real.exp (-y/2) ∧ both g ≤ 2 ∧
      both S ≤ m * ((8*y)^p.K * p.K) ∧
      let F := loom (g * line p.nc A y) d
      ∃ e, OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame p.R F e S.val ∧ OAI.NumberTheory.Transcendence.IteratedPeriods.Antipodal p.R p.w F := by
  have yp : 0 ≤ y := (by positivity : (0:ℝ) ≤ 4*m).trans hy
  let t := y * (2 * Real.pi)
  have ty : y ≤ t := le_mul_of_one_le_right yp (by linarith [Real.two_le_pi])
  obtain ⟨F,g,D,err,f,v,s,c⟩ := h.ray _ (ky.trans ty)
  rw [logRay_def,mul_div_cancel_right₀ _ (by positivity), ← a] at f
  have f' : F = loom (g * line p.nc A y) d := by
    rw [line, ← mul_assoc,loom,Units.val_mul,FlagInterpolation.push_mul]
    exact f
  obtain ⟨e,s₀,r⟩ := OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame.of_positive v.1
  obtain ⟨S,rfl⟩ := r.isUnit
  have rank : (Fintype.card n : ℝ) ≤ m := by exact_mod_cast h.rank
  have err' := err.trans (Real.exp_le_exp.mpr (show -t/2 ≤ -y/2 by linarith))
  refine ⟨g,S,err',error_bound _ (by linarith) err',?_,?_⟩
  · rw [← mul_inv_cancel_left (complexify D) S]
    refine (both_mul ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right rank (by positivity)))
    rw [both_complexify]
    refine mul_le_mul_of_nonneg_left (mul_le_mul (s.trans (pow_le_pow_left₀ (yp.trans ty) ?_ _))
      (c _ S r) ((norm_nonneg _).trans (le_max_left ..)) (by positivity)) (by positivity)
    rw [mul_comm 8]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.pi_le_four]) yp
  · rw [← f']; exact ⟨_,r,v⟩

end GermGeometry
end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
