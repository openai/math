module

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import OAI.NumberTheory.Transcendence.Exponential.Siegel.MatrixAnalytic
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Convergence

/-!
# Descending to the disk
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open Transport OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι}
variable {n : Type} [DecidableEq n] [Fintype n]

open MatrixAnalytic
open Filter _root_.Topology
open scoped Real

local notation "θ" => (2 * π * Complex.I : ℂ)

lemma lift_q {w : ℂ} (hw : w ≠ 0) :
    ∃ l : ℂ → ℂ, AnalyticAt ℂ l w ∧ ∀ᶠ z in 𝓝 w, Puiseux.q (l z) = z := by
  obtain ⟨τ,hτ⟩ := q_surj hw
  refine ⟨fun z => Complex.log (z/w) / θ + τ, ?_, ?_⟩
  · exact (((show AnalyticAt ℂ (fun z => z/w) w from analyticAt_id.div_const).clog (by simp [hw])).div_const).add analyticAt_const
  · filter_upwards [eventually_ne_nhds hw] with z hz
    rw [Puiseux.q_add,hτ,Puiseux.q,mul_div_cancel₀ _ (by simp [Real.pi_ne_zero]),
      Complex.exp_log (div_ne_zero hz hw),div_mul_cancel₀ _ hw]

open NormedSpace

@[expose] def wave (N : Matrix n n ℂ) (z : ℂ) := exp (z • N)

variable (N : Matrix n n ℂ)

lemma wave_add (z w) : wave N (z+w) = wave N z * wave N w := by
  unfold wave
  rw [add_smul,Matrix.exp_add_of_commute]
  exact (((Commute.refl N).smul_left _).smul_right _)

lemma wave_zero : wave N 0 = 1 := by simp [wave]

lemma wave_unit (z) : IsUnit (wave N z) := by
  open scoped Matrix.Norms.Operator in
    exact Matrix.isUnit_exp _

lemma analytic_wave (z) : AnalyticAt ℂ (wave N) z := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  open scoped Matrix.Norms.Operator in
    exact Eventually.of_forall fun _ => (hasDerivAt_exp_smul_const N _).differentiableAt

lemma descend {r : ℝ} {P : ℂ → GL n ℂ}
    (hp : ∀ z, ‖Puiseux.q z‖ < r → AnalyticAt ℂ (fun z => (P z).val) z)
    (ht : ∀ z, ‖Puiseux.q z‖ ≤ r → (P (z+1)).val = exp N * (P z).val)
    {G : ℂ → Matrix n n ℂ} (hg : AnalyticAt ℂ G 0) (hg0 : IsUnit (G 0))
    (h : ∀ᶠ z in comap Puiseux.q (𝓝 0), (P z).val = wave N z * G (Puiseux.q z)) :
    ∃ F : ℂ → GL n ℂ, (F 0).val = G 0 ∧
      (∀ z, ‖Puiseux.q z‖ ≤ r → (P z).val = wave N z * (F (Puiseux.q z)).val) ∧
      (∀ w, ‖w‖ < r → AnalyticAt ℂ (fun w => (F w).val) w) := by
  classical
  let Q z := wave N (-z) * (P z).val
  let S z := if ‖Puiseux.q z‖ ≤ r then Q z else 0
  have per : Function.Periodic S 1 := by
    intro z
    dsimp [S]
    rw [Puiseux.q_add_one]
    split
    next h =>
      dsimp [Q]
      rw [ht _ h, show exp N = wave N 1 by simp [wave], ← mul_assoc, ← wave_add]
      congr 2; ring
    next => rfl
  have eq z w (e : Puiseux.q z = Puiseux.q w) : S z = S w := by
    obtain ⟨n,h⟩ := Complex.exp_eq_exp_iff_exists_int.mp e
    rw [show z = w + n * 1 by
      apply mul_left_cancel₀ (show θ ≠ 0 by simp [Real.pi_ne_zero])
      rw [h]; ring,
      per.int_mul]
  have point (w : ℂ) : ∃ f : GL n ℂ, (w = 0 → f.val = G 0) ∧
      ∀ z, Puiseux.q z = w → ‖w‖ ≤ r → Q z = f.val := by
    by_cases e : w = 0
    · exact ⟨hg0.unit,fun _ => rfl,fun z hz => False.elim (Puiseux.q_ne z (hz.trans e))⟩
    obtain ⟨u,hu⟩ := q_surj e
    refine ⟨(show IsUnit (Q u) from (wave_unit _ _).mul (P u).isUnit).unit,
      fun hw => False.elim (e hw),fun z hz hw => ?_⟩
    change _ = Q u
    simpa [S,hu,hz,hw] using eq z u (hz.trans hu.symm)
  choose F e l using point
  refine ⟨F,e _ rfl,fun z hz => ?_, fun w hw => ?_⟩
  · rw [← l _ z rfl hz]
    dsimp [Q]
    rw [← mul_assoc,← wave_add,add_neg_cancel,wave_zero,one_mul]
  · have ev := (continuous_norm.tendsto w).eventually (gt_mem_nhds hw)
    by_cases h0 : w = 0
    · subst w
      apply hg.congr
      obtain ⟨_,hs,hs'⟩ := h
      filter_upwards [ev,hs] with w hw ws
      by_cases wz : w = 0
      · subst w; exact (e _ rfl).symm
      obtain ⟨z,rfl⟩ := q_surj wz
      rw [← l _ z rfl hw.le]
      dsimp [Q]
      have hz : (P z).val = _ := hs' (a := z) ws
      rw [hz, ← mul_assoc, ← wave_add, neg_add_cancel,wave_zero,one_mul]
    obtain ⟨j,hj,jq⟩ := lift_q h0
    have qa : AnalyticAt ℂ Q (j w) :=
      ((analytic_wave _ _).comp analyticAt_id.neg).matrix_mul
        (hp _ (by rwa [jq.self_of_nhds]))
    exact (qa.comp hj).congr (by
      filter_upwards [jq,ev] with v h hv using l _ (j v) h hv.le)

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
