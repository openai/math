module
public import OAI.NumberTheory.BSD.C10.Pair.Average
public import OAI.NumberTheory.BSD.C10.Pair.Precision
public import OAI.NumberTheory.BSD.C10.Pair.Core
import OAI.NumberTheory.BSD.C10.Pair.Cross
import OAI.NumberTheory.BSD.C09.Quaternion.Basic

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10.Pair
open QHerm Filter ShaFiniteness Stage Transport
open scoped Matrix.Norms.Frobenius

open MeasureTheory in
private theorem mean_mono (Ω : Sample) {f g : Ω → ℝ} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ᵐ x ∂Ω.law, f x ≤ g x) : Ω.mean f ≤ Ω.mean g := by
  rw [Ω.mean_eq_cont hf, Ω.mean_eq_cont hg]
  exact integral_mono_ae (Ω.integrable_cont hf) (Ω.integrable_cont hg) h

open MeasureTheory in
private theorem mean_pos (Ω : Sample) {f : Ω → ℝ} (hf : Continuous f)
    (h : ∀ x, 0 < f x) : 0 < Ω.mean f := by
  rw [Ω.mean_eq_cont hf, integral_pos_iff_support_of_nonneg (fun x => (h x).le)
    (Ω.integrable_cont hf), show Function.support f = Set.univ from Set.eq_univ_of_forall (fun x => (h x).ne')]
  simp

variable {e : Engine} {n : ℕ} {ε : ℝ}

namespace Fusion

variable (g : Fusion e n)

abbrev size (c : Calibration e.a ε) := M c.noise g.weave c.η 0
abbrev budget (c : Calibration e.a ε) := F c.noise (bot g.weave c.η) 0

variable [e.Good] [e.N.Master] [DSL] [QueryAPI] [e.Queryable] [Balance e]
variable [Slot.Core e.C] [Slot.Core e.L]
variable {c : Calibration e.a ε} (h : Sharp e.N n c)
include h

theorem core (q : QHerm Bool) : (g.seed c.noise c.η_pos q).Core where
  vol_S := loom_vol e n
  shift I Z θ φ := by
    dsimp only [seed]
    have he : home φ = home θ + diagonal (fun i => (φ i : ℝ) - θ i) := by
      rw [home, home, ← diagonal_add]; congr 1; funext; dsimp; ring
    rw [varX, varX, he, add_assoc, add_comm Z]
  edge_approx := by
    dsimp only [seed]
    simp_rw [pegs, External.Slot.cut_lim, External.Slot.tens_lim]
    exact CrossApprox.slot g.approx _ _
  massAt_pos θ := by
    rw [seed_pair, PairSeed.massAt]
    dsimp only [seed]
    rw [varX, add_zero]
    exact g.m_pos h (c.home_box θ)

theorem size_pos : 0 < g.size c := by
  rw [size, M_mean]
  exact mean_pos _ (cont_sample _ _ zone_zero)
    (fun θ => by rw [add_zero]; exact g.m_pos h (c.home_box θ))

theorem fine_avg {x : QCol Bool} (hx : ‖x‖ = 1) {r s s' : ℝ} (hr : 0 < r)
    (hs : (targetForm e.a center).eval x + c.d ≤ s) (hs' : s ≤ s') :
    g.budget c x r s' - g.budget c x r s ≤ c.d * g.size c := by
  rw [budget, F_mean, F_mean, size, M_mean, ← Sample.mean_sub, ← Sample.mean_const_mul]
  refine mean_mono _ ((f_cont c.noise zone_zero _ _ _ _).sub
    (f_cont c.noise zone_zero _ _ _ _))
    (continuous_const.mul (cont_sample _ _ zone_zero)) ?_
  refine c.accurate.support.mono fun θ hθ => ?_
  rw [point_center] at hθ
  rw [add_zero]
  refine g.precision h (c.home_box θ) x hx hr ((hθ x).trans ?_) hs'
  rwa [eval_add, eval_smul, eval_one, hx, one_pow, mul_one]

end Fusion

namespace Slope

variable {g : Fusion e n} {c : Calibration e.a ε}
variable {Q : QHerm two → QHerm two} (hq : Slope c.noise g.weave c.η Q)

include hq

def score (_ : Slope c.noise g.weave c.η Q) : QHerm Bool := (g.size c)⁻¹ • Q 0

theorem score_eval (x : QCol Bool) :
    hq.score.eval x = (Q 0).eval x / g.size c := by
  rw [score, eval_smul, div_eq_inv_mul]

variable [e.Good] [e.N.Master] [DSL] [QueryAPI] [e.Queryable] [Balance e]
variable [Slot.Core e.C] [Slot.Core e.L]
variable (h : Sharp e.N n c)
include h

theorem score_nn : 0 ≤ hq.score :=
  smul_nonneg (inv_pos.mpr (g.size_pos h)).le ((hq.steady _ zone_zero).pos zone_zero)

theorem score_le : hq.score ≤ (e.a : ℝ) • 1 := by
  intro x
  rw [score_eval, eval_smul, eval_one]
  exact (div_le_iff₀ (g.size_pos h)).mpr ((hq.steady _ zone_zero).eval_le zone_zero x)

theorem score_le_target : hq.score ≤ targetForm e.a center + (2*c.d) • 1 := by
  refine le_iff_unit.mpr fun x hx => ?_
  rw [score_eval, eval_add, eval_smul, eval_one, hx, one_pow, mul_one,
    two_mul, ← add_assoc, div_le_iff₀ (g.size_pos h), add_mul]
  apply le_of_tendsto ((hq.steady _ zone_zero).tends x)
  have hs : 0 ≤ (targetForm e.a center).eval x + c.d :=
    add_nonneg (by
      rw [← eval_zero x]
      exact (targetForm_pd center_pd c.ha).nonneg x) c.d_pos.le
  filter_upwards [eventually_gt_atTop ((targetForm e.a center).eval x + c.d)] with r hr
  exact (sub_le_iff_le_add'.mp (g.fine_avg h hx (hs.trans_lt hr) le_rfl hr.le)).trans
    (add_le_add (F_le c.noise g.weave c.η zone_zero x (hs.trans_lt hr).le hs) le_rfl)

theorem close :
    ‖hq.score - targetForm e.a center‖ ≤ c.u ∧ ∀ i j,
    |c.noise.DD i j (fun θ => m g.weave c.η (home θ + 0)) / g.size c -
      contract e.a hq.score (rankOne (QCol.e i)) (rankOne (QCol.e j))| ≤ c.u := by
  rw [Fusion.size, M_eq _ _ _ zone_zero]
  refine (lump_good h).transfer (cont_sample g.weave c.η zone_zero) g.scale_pos
    (fun θ => ?_) (hq.score_le_target h) (fun i => ?_)
  · rw [add_zero]
    exact g.mass_weave (room_home θ)
  · rw [← eval_e, score_eval, hq.sampled.eval_e zone_zero, Fusion.size, M_eq _ _ _ zone_zero]

theorem score_offdiag : e.a / 40 ≤ (hq.score false true).re :=
  offdiag ((hq.close h).1.trans c.u_small)

theorem fine_score {x : QCol Bool} (hx : ‖x‖ = 1) {r s s' : ℝ} (hr : 0 < r)
    (hs : hq.score.eval x + ε ≤ s) (hs' : s ≤ s') :
    g.budget c x r s' - g.budget c x r s ≤ ε * g.size c := by
  have ht := le_norm_smul (targetForm e.a center - hq.score) x
  rw [norm_sub_rev, eval_sub, eval_smul, eval_one, hx, one_pow, mul_one] at ht
  have ht' := ht.trans (hq.close h).1
  refine (g.fine_avg h hx hr ?_ hs').trans (mul_le_mul_of_nonneg_right ?_ (g.size_pos h).le)
  · linarith only [ht', hs, c.d_le, c.u_le]
  · linarith only [c.d_le, c.u_le, c.d_pos]

end Slope

end OAI.NumberTheory.BSD.C10.Pair
