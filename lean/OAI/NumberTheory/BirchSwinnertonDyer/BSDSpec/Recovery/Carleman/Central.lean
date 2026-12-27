module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman.Tests
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Explicit holomorphic terms for the central potential

We prove holomorphy where it is promised for ordinary lists.
A clipped version with test-norm bounds lets us handle the stronger
observation model (there, we just need evaluation accuracy).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman

open Complex Filter

/-- A choice (up to imaginary constant) of logarithm, varying from
a base point `a`; also clipped elsewhere. -/
def branch (H : ℕ) (a b : ℂ) : ℂ :=
  logR H a + shortLog ((b-a) * recR H a)

def baseTerm (H : ℕ) (v : ℂ → ℂ) (w : ℂ) : ℂ :=
  logR H (v w - v H) + entire (v w - v H)

def core (H : ℕ) (v : ℂ → ℂ) (z : ℂ) : ℂ :=
  branch H (dslope v 0 0) (dslope v 0 z) + entire (v 0 - v z) - baseTerm H v 0

def limb (H : ℕ) (v : ℂ → ℂ) (w z : ℂ) : ℂ :=
  branch H (v w - v 0) (v w - v z) + entire (v w - v z) - baseTerm H v w

variable {H N : ℕ} {v : ℂ → ℂ} {z w : ℂ}

private lemma branch_ok (hH : 1 ≤ (H:ℝ)) {f : ℂ → ℂ} {a : ℂ}
    (hf : AnalyticAt ℂ f z) (ha : 1 ≤ H^2 * ‖a‖) (hs : 2 * ‖f z - a‖ ≤ ‖a‖) :
    AnalyticAt ℂ (fun x => branch H a (f x)) z ∧ f z ≠ 0 ∧
      (branch H a (f z)).re = Real.log ‖f z‖ := by
  let g x := (f x - a) * recR H a
  have ga : AnalyticAt ℂ g z := (hf.sub analyticAt_const).mul analyticAt_const
  have hn := ne_R ha
  have h : ‖g z‖ < 3/4 := by
    unfold g
    rw [recR_eq hH ha, ← div_eq_mul_inv, norm_div, div_lt_iff₀ (norm_pos_iff.mpr hn)]
    linarith [norm_pos_iff.mpr hn]
  have slit := mem_slitPlane_of_norm_lt_one (h.trans (by norm_num))
  constructor
  · have l : AnalyticAt ℂ (fun x => log (1 + g x)) z :=
      (analyticAt_const.add ga).clog slit
    refine analyticAt_const.add (l.congr ?_)
    filter_upwards [ga.continuousAt.norm.eventually (gt_mem_nhds h)] with x hx
    exact (shortLog_eq hx.le).symm
  have e : f z = a * (1 + g z) := by
    unfold g
    rw [recR_eq hH ha]
    field_simp; ring
  have h1 := slitPlane_ne_zero slit
  refine ⟨by rw [e]; exact mul_ne_zero hn h1, ?_⟩
  rw [branch, logR_eq hH ha, shortLog_eq h.le, add_re, ofReal_re, log_re, e,
    norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hn) (norm_ne_zero_iff.mpr h1)]

lemma Scale.zero_view (s : Scale H N) : (0:ℂ) ∈ fieldOfView H :=
  s.ball_view (by rw [norm_zero]; positivity)

lemma Scale.quarter (s : Scale H N) (hz : ‖z‖ ≤ 1/4) : z ∈ win H :=
  s.inside (s.ball_view (by linarith [s.big]))

namespace Stage

variable (s : Stage H N v)
include s

private lemma resolvable (hz : z ∈ win H) (hw : w ∈ win H)
    (hd : 1 ≤ H * dist z w) :
    1 ≤ H^2 * ‖v z - v w‖ := by
  have h := s.sep hz hw
  have l : 1/2 * dist z w ≤ 1000000 * dist (v z) (v w) :=
    (mul_le_mul_of_nonneg_right s.ell dist_nonneg).trans h
  rw [← dist_eq_norm_sub]
  linarith [mul_le_mul_of_nonneg_left l s.posH.le,
    mul_le_mul_of_nonneg_right (show 2000000 ≤ (H:ℝ) by linarith [s.big])
      (mul_nonneg s.posH.le (dist_nonneg (x := v z) (y := v w)))]

private lemma base_real (hw : w ∈ win H) (hl : w.re ≤ 1) :
    (baseTerm H v w).re = kernelE v w H := by
  have d : 1 ≤ dist w (H:ℂ) := by
    rw [dist_comm, dist_eq_norm_sub]
    refine le_trans ?_ (re_le_norm _)
    rw [sub_re, natCast_re]
    linarith [s.big]
  have h := s.resolvable hw (s.inside (s.hall_view (hall_end H)))
    (one_le_mul_of_one_le_of_one_le s.oneH d)
  rw [baseTerm, logR_eq s.oneH h, add_re, ofReal_re, kernelE, regLog, ite_eq_right (ne_R h)]

private lemma central_analytic (x : ℂ) (hx : dist x 0 ≤ (H:ℝ)/2) :
    AnalyticAt ℂ v x :=
  s.analytic (s.inside (s.ball_view (by simpa using hx)))

private lemma dd_top (z : ℂ) (hz : dist z 0 ≤ (H:ℝ)/2) :
    ‖dslope v 0 z‖ ≤ 20 * Real.log N := by
  have p := s.posH
  refine (dd_upper (half_pos p) s.central_analytic (B := 5*H*Real.log N)
    (fun x hx => ?_) hz).trans (le_of_eq ?_)
  · rw [dist_zero_right] at hx
    exact s.flat (s.inside (s.ball_view hx)) hx
  field_simp
  ring

private lemma dd_stable (hz : ‖z‖ ≤ 10^9) :
    8 * ‖dslope v 0 z - dslope v 0 0‖ ≤ ‖dslope v 0 0‖ := by
  have := start_re s.floor
  have h := dd_lip (half_pos s.posH) (fun x hx => dslope_analytic (s.central_analytic x hx) 0)
    s.dd_top (z := z) (by rw [dist_zero_right]; linarith)
  rw [dist_zero_right, ← mul_div_assoc] at h
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 8)).trans
    (le_trans ?_ (s.dd_lower s.zero_view (s.inside s.zero_view)))
  rw [← mul_div_assoc, div_le_iff₀ (half_pos s.posH)]
  linarith [mul_le_mul_of_nonneg_right
    (show 640000000 * ‖z‖ ≤ (H:ℝ) by linarith) s.logPos.le]

private lemma dd_ratio (hz : ‖z‖ ≤ 1/4)
    (hw : w ∈ win H) (hg : 4 * ‖z‖ ≤ ‖w‖) :
    2 * ‖v z - v 0‖ ≤ ‖v w - v 0‖ := by
  rw [dd_eq, dd_eq v, dist_zero_right, dist_zero_right]
  rcases le_total ‖w‖ (10^9) with h|h
  · have c : ‖dslope v 0 z‖ ≤ 2 * ‖dslope v 0 w‖ := by
      have b := norm_le_norm_sub_add (dslope v 0 0) (dslope v 0 w)
      rw [norm_sub_rev] at b
      linarith [norm_nonneg (dslope v 0 w), norm_le_norm_sub_add (dslope v 0 z) (dslope v 0 0),
        s.dd_stable h, s.dd_stable (show ‖z‖ ≤ 10^9 by linarith)]
    linarith [mul_le_mul_of_nonneg_left c (norm_nonneg z),
      mul_le_mul_of_nonneg_right hg (norm_nonneg (dslope v 0 w))]
  · have b := s.dd_top z (by rw [dist_zero_right]; linarith [s.big])
    linarith [mul_le_mul hz b (norm_nonneg _) (by norm_num),
      mul_le_mul h (s.dd_lower s.zero_view hw)
        (by positivity) (norm_nonneg _), s.logPos]

private lemma limb_ok (hz : ‖z‖ ≤ 1/4)
    (hw : w ∈ win H) (hl : w.re ≤ 1) (hd : 1 ≤ H * ‖w‖) (hg : 4 * ‖z‖ ≤ ‖w‖) :
    AnalyticAt ℂ (limb H v w) z ∧
      (limb H v w z).re = kernelE v w z - kernelE v w H := by
  have a : AnalyticAt ℂ (fun x => v w - v x) z :=
    analyticAt_const.sub (s.analytic (s.quarter hz))
  have h := s.resolvable hw (s.inside s.zero_view) (by simpa)
  obtain ⟨b, hn, e⟩ := branch_ok s.oneH a h (by
    rw [sub_sub_sub_cancel_left, norm_sub_rev]
    exact s.dd_ratio hz hw hg)
  refine ⟨(b.add ((analytic_entire _).comp a)).sub analyticAt_const, ?_⟩
  rw [limb, sub_re, add_re, e, kernelE, regLog, ite_eq_right hn, s.base_real hw hl]

lemma core_ok (hz : ‖z‖ ≤ 1/4) :
    AnalyticAt ℂ (core H v) z ∧
      (core H v z).re = row H v 0 z - Real.log ‖z‖ := by
  have i := s.inside s.zero_view
  have h : 1 ≤ H^2 * ‖dslope v 0 0‖ := by
    have late := start_re s.floor
    refine le_trans ?_ (mul_le_mul (sq_le_sq' (by linarith) late)
      (s.dd_lower s.zero_view i) (by positivity) (by positivity))
    linarith [s.ell]
  have a := s.analytic (s.quarter hz)
  obtain ⟨b, hn, e⟩ := branch_ok s.oneH (dslope_analytic a 0) h
    (by linarith [s.dd_stable (show ‖z‖ ≤ 10^9 by linarith),
      norm_nonneg (dslope v 0 0)])
  refine ⟨(b.add ((analytic_entire _).comp (analyticAt_const.sub a))).sub analyticAt_const, ?_⟩
  have d : dslope (fun x => v 0 - v x) 0 z = -dslope v 0 z := by
    obtain rfl | nz := eq_or_ne z 0
    · rw [dslope_same, dslope_same, deriv_const_sub]
    · rw [dslope_of_ne _ nz, dslope_of_ne _ nz, slope_def_field, slope_def_field]
      ring
  have l : (0:ℂ).re ≤ 1 := by simp
  rw [core, sub_re, add_re, e, row, s.full_chi s.zero_view l, one_mul,
    kernelE, regLog_split (q := fun x => v 0 - v x) (a := 0) (sub_self _)
      (by rwa [d, neg_ne_zero]),
    d, sub_zero, norm_neg, s.base_real i l]
  ring

end Stage

def bump (H : ℕ) (w : ℂ) : ℝ := min (max (2 - H * ‖project w‖) 0) 1

def side (H : ℕ) (v : ℂ → ℂ) (w z : ℂ) : ℂ :=
  (1 - (bump H w : ℂ)) * χ H (project w) * limb H v (project w) z

lemma bump_low (hw : H * ‖project w‖ ≤ 1) : bump H w = 1 :=
  min_eq_right (le_max_of_le_left (by linarith))

lemma bump_high (hw : 2 ≤ H * ‖project w‖) : bump H w = 0 := by
  rw [bump, max_eq_right (sub_nonpos.mpr hw), min_eq_left zero_le_one]

lemma Scale.ring_high (s : Scale H N) (hw : w.re = -1) :
    1 ≤ ‖project w‖ ∧ bump H w = 0 := by
  have a : 1 ≤ ‖project w‖ := by
    rw [project_left (by rw [hw]; norm_num)]
    simpa [hw] using abs_re_le_norm w
  exact ⟨a, bump_high (s.twoH.trans (le_mul_of_one_le_right s.posH.le a))⟩

open FP in
@[fun_prop] lemma bump_AR {α : Type} [Code α] {h : α → ℕ} {f : α → ℂ}
    (hh : F h) (hf : AC f) : AR (fun i => bump (h i) (f i)) := by
  unfold bump
  with_reducible_and_instances fun_prop

private lemma Scale.bump_both (s : Scale H N) : Both H (fun w => bump H w) 1 := by
  refine ⟨s.twoH, fun w => ?_, fun w x => ?_⟩
  · rw [norm_real, Real.norm_eq_abs, pow_one, bump,
      abs_of_nonneg (le_min (le_max_right ..) zero_le_one)]
    exact (min_le_right ..).trans s.oneH
  rw [← ofReal_sub, norm_real, Real.norm_eq_abs, pow_one]
  have h : LipschitzWith H (fun w => 2 - H * ‖project w‖) := by
    refine .of_dist_le_mul (fun z y => ?_)
    rw [Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm, ← mul_sub,
      abs_mul, abs_of_nonneg s.posH.le]
    simp only [NNReal.coe_natCast]
    apply mul_le_mul_of_nonneg_left _ s.posH.le
    rw [← Real.dist_eq]
    exact (dist_norm_norm_le ..).trans (by rw [← dist_eq_norm_sub]; exact project_lip ..)
  have k : LipschitzWith H (bump H) := by
    simpa using! ((h.max (.const 0)).min (.const 1))
  simpa [Real.dist_eq] using k.dist_le_mul w x

lemma Scale.bump_trial (s : Scale H N) : Trial H ((H:ℝ)^1) (fun w => bump H w) := by
  refine s.bump_both.trial (fun w hw => ofReal_eq_zero.mpr (bump_high ?_))
  rw [project_left (le_of_not_gt (fun h => hw (Or.inr h)))]
  have h : (H:ℝ) - 1 ≤ ‖w‖ := le_of_not_gt (fun h => hw (Or.inl h))
  nlinarith [s.twoH]

namespace Stage
variable (s : Stage H N v)
include s

lemma side_ok (hz : ‖z‖ ≤ 1/4)
    (hg : bump H w ≠ 1 → 4 * ‖z‖ ≤ ‖project w‖) :
    AnalyticAt ℂ (side H v w) z ∧
      (side H v w z).re = (1 - bump H w) * row H v (project w) z := by
  by_cases hb : bump H w = 1
  · unfold side
    simp only [hb, ofReal_one, sub_self, zero_mul, zero_re]
    exact ⟨analyticAt_const,trivial⟩
  by_cases hc : χ H (project w) = 0
  · unfold side row
    simp only [hc, ofReal_zero, mul_zero, zero_mul, zero_re]
    exact ⟨analyticAt_const,trivial⟩
  obtain ⟨a,e⟩ := s.limb_ok hz (s.chi_win hc) (project_one _)
    (le_of_not_ge (fun h => hb (bump_low h))) (hg hb)
  refine ⟨analyticAt_const.mul a, ?_⟩
  simp [row, side, e, mul_assoc]

lemma side_trial (hz : z ∈ hall H) : Trial H ((H:ℝ)^100) (fun w => side H v w z) := by
  have b (x : ℂ) := s.both.proj.sub (Both.const s.twoH (s.bound x))
  have r (x : ℂ) (hx : x ∈ hall H) (w : ℂ) :
      (v (project w) - v x).re ≤ 60 * Real.log H := by
    rw [sub_re]
    have h := s.left (project_one w)
    unfold rad at h
    have : 0 ≤ κ := by linarith [κ_bounds.1]
    linarith [s.near hx, mul_nonneg this s.logPos.le, s.log]
  have a := (b 0).viaLog.add (((b z).sub (b 0)).mul (b 0).viaRec).short
  have c := (b H).viaLog.add ((b H).viaEntire (r _ (hall_end H)))
  have d := (a.add ((b z).viaEntire (r _ hz))).sub c
  have e := (((Both.one s.twoH).sub s.bump_both).mul s.chiBoth.proj).mul d
  have k : Both H (fun w => side H v w z) 100 := e.mono (by decide)
  refine k.trial (fun w hw => ?_)
  rw [side, s.chi_off hw, ofReal_zero, mul_zero, zero_mul]

end Stage
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman
