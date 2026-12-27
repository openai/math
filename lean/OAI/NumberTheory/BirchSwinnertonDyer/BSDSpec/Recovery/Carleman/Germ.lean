module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman.Central
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Target.LocalLog
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Germ recovery

The actual finite holomorphic expression, its real-part formula,
perturbation stability even under bounded-Lipschitz error, and
overall germ accuracy at any valid stage for which previous traces
are correct. Also read out the rank.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman

open Complex Filter Metric
open scoped Topology

/-- For analytic correction. -/
def localTerm (d : ℕ) (z : ℂ) : ℂ :=
  shortLog (-twist d ⟨max (-1/2) z.re, z.im⟩)

def recoup (t : ℕ → ℤ) (N : ℕ) (z : ℂ) : ℂ :=
  ∑ d ∈ Finset.range N, a t d * localTerm d z

variable {d H N : ℕ} {z : ℂ} {t u : ℕ → ℤ}

private lemma local_ok (hd : IsPrimePow d) (hz : ‖z‖ ≤ 1/4) :
    AnalyticAt ℂ (localTerm d) z ∧
      (localTerm d z).re = regLog (fun w => 1 - twist d w) z := by
  have hz' : -1/2 < z.re := by linarith [(abs_le.mp (abs_re_le_norm z)).1]
  have k (w : ℂ) (hw : -1/2 ≤ w.re) : ‖-twist d w‖ ≤ 3/4 :=
    (norm_neg _).trans_le (twist_small hd.one_lt hw)
  have e (w : ℂ) (hw : -1/2 ≤ w.re) :
      localTerm d w = log (1 - twist d w) := by
    rw [localTerm, max_eq_right hw]
    exact shortLog_eq (k w hw)
  have slit : 1 - twist d z ∈ slitPlane :=
    mem_slitPlane_of_norm_lt_one ((k z hz'.le).trans_lt (by norm_num))
  constructor
  · refine ((analyticAt_const.sub (twist_analytic d z)).clog slit).congr ?_
    filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds hz')] with w hw
    exact (e w hw.le).symm
  rw [e z hz'.le, log_re, regLog, ite_eq_right (slitPlane_ne_zero slit)]

private lemma recoup_ok (t : ℕ → ℤ) (N : ℕ) (hz : ‖z‖ ≤ 1/4) :
    AnalyticAt ℂ (recoup t N) z ∧ (recoup t N z).re = adjustment t N z := by
  constructor
  · refine Finset.analyticAt_fun_sum _ (fun d _ => ?_)
    by_cases hd : IsPrimePow d
    · exact analyticAt_const.mul (local_ok hd hz).1
    simp only [a_zero hd, Rat.cast_zero, zero_mul]
    exact analyticAt_const
  rw [recoup, re_sum]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  by_cases hd : IsPrimePow d
  · simp [(local_ok hd hz).2]
  simp [a_zero hd]

private lemma recoup_congr (h : ∀ m < N, t m = u m) (z : ℂ) :
    recoup t N z = recoup u N z :=
  Finset.sum_congr rfl (fun d hd => by rw [a_congr h (Finset.mem_range.mp hd)])

/-- The returned holomorphic domain. For input o, use `aperture H (view o)`.
Compare distances of projected locations from zero with
1/H and 4|z| (in particular exact rational comparisons after squaring).
-/
def aperture (H : ℕ) (ps : Sheet) : Set ℂ :=
  {z | ‖z‖ ≤ 1/4 ∧ ∀ p ∈ ps, 1 < H * ‖project p.1‖ → 4 * ‖z‖ ≤ ‖project p.1‖}

def pageTerm (t : ℕ → ℤ) (H N : ℕ) (v : ℂ → ℂ) (ps : Sheet) (r : ℝ) (z : ℂ) : ℂ :=
  r * core H v z + evalSum ps (fun w => side H v w z) - recoup t N z

def expression (t : ℕ → ℤ) (H N : ℕ) (v : ℂ → ℂ) (ps : Sheet) (r : ℝ) (z : ℂ) : ℂ :=
  pageTerm t H N v ps r z - (pageTerm t H N v ps r 0).im * I

def massRead (H : ℕ) (o : Obs) : ℝ := (listen o (fun w => bump H w)).re

variable {T : Target} {v g : ℂ → ℂ} {ps : Sheet} {r : ℝ} {o : Obs}

private lemma eval_re (ps : Sheet) (f : ℂ → ℂ) :
    (evalSum ps f).re = evalSum ps (fun w => (f w).re) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [evalSum_cons, ih, real_smul]

lemma expression_im : (expression t H N v ps r 0).im = 0 := by simp [expression]

theorem Stage.expression_at (s : Stage H N v)
    (hz : z ∈ aperture H ps) (t : ℕ → ℤ) (r : ℝ) :
    AnalyticAt ℂ (expression t H N v ps r) z ∧
      (expression t H N v ps r z).re =
        r * (row H v 0 z - Real.log ‖z‖) +
        evalSum ps (fun w => (1 - bump H w) * row H v (project w) z) -
        adjustment t N z := by
  obtain ⟨a,e⟩ := s.core_ok hz.1
  have b (p : ℂ × ℝ) (hp : p ∈ ps) :=
    s.side_ok hz.1 (fun hb => hz.2 p hp (lt_of_not_ge (fun h => hb (bump_low h))))
  obtain ⟨c,d⟩ := recoup_ok t N hz.1
  constructor
  · exact (((analyticAt_const.mul a).add (evalSum_analytic
      (fun p hp => (b p hp).1))).sub c).sub analyticAt_const
  rw [expression, sub_re, pageTerm, sub_re, add_re, d, eval_re,
    evalSum_congr ps (g := fun w => (1 - bump H w) * row H v (project w) z)
      (fun p hp => (b p hp).2)]
  simp [e]

lemma Scale.aperture_seen (s : Scale H N) :
    aperture H (view o) ⊆ aperture H (seenList t H N o) := by
  rintro z ⟨hz,h⟩
  refine ⟨hz,fun p hp => ?_⟩
  rcases List.mem_append.mp hp with hv | hr
  · exact h p hv
  intro
  linarith [(s.ring_high (ringPoles_re hr)).1]

structure Charter (T : Target) (H : ℕ) (g : ℂ → ℂ) (r : ℝ) : Prop where
  pos : 0 < r
  small : 16*r ≤ 1
  wide : 1 ≤ H * r
  center : g 0 = Real.log T.X.B
  normalized {w : ℂ} : ‖w‖ ≤ 3*r → AnalyticAt ℂ g w ∧
    (g w).re = T.v w - T.A.rank * Real.log ‖w‖
  sep {w : ℂ} : w ∈ T.poles → w ≠ 0 → 16*r ≤ ‖w‖
  lip {z w : ℂ} : ‖z‖ ≤ 3*r → ‖w‖ ≤ 3*r → ‖g z - g w‖ ≤ H * ‖z-w‖

lemma eventually_charter (T : Target) :
    ∃ r g, ∀ᶠ H in atTop, Charter T H g r := by
  obtain ⟨g,hg,h0,h,-⟩ := T.local_log 0
  simp only [T.spectrum.center.1, sub_zero] at h
  obtain ⟨K,s,hs,hK⟩ := hg.hasStrictFDerivAt.exists_lipschitzOnWith
  have hp : ∀ᶠ w in 𝓝 (0:ℂ), w ≠ 0 → w ∉ T.poles :=
    eventually_nhdsWithin_iff.mp (T.eventually_poles 0)
  obtain ⟨R,hR,i⟩ := nhds_basis_closedBall.mem_iff.mp
    ((hg.eventually_analyticAt.and h).and (hp.and (show ∀ᶠ w in 𝓝 (0:ℂ), w ∈ s from hs)))
  let r := min R 1 / 16
  have hr : 0 < r := by unfold r; positivity
  have hrR : 16*r ≤ R := by unfold r; linarith [min_le_left R 1]
  refine ⟨r,g, ?_⟩
  have l {w : ℂ} (hw : ‖w‖ ≤ 3*r) := i
    (mem_closedBall_zero_iff.mpr (hw.trans (by linarith)))
  have high (x : ℝ) : ∀ᶠ H : ℕ in atTop, x ≤ H :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x)
  filter_upwards [high (1/r), high K] with H hb hc
  refine ⟨hr, by unfold r; linarith [min_le_right R 1], (div_le_iff₀ hr).mp hb,
    by rw [h0, T.spectrum.center.2], fun hw => (l hw).1, ?_, ?_⟩
  · intro w hw hn
    by_contra! k
    exact (i (mem_closedBall_zero_iff.mpr (k.le.trans hrR))).2.1 hn hw
  · intro z w hz hw
    rw [← dist_eq_norm_sub, ← dist_eq_norm_sub]
    exact (hK.dist_le_mul _ (l hz).2.2 _ (l hw).2.2).trans
      (mul_le_mul_of_nonneg_right hc dist_nonneg)

/-- Extra property available in the ordinary list model. -/
def Located (T : Target) (H : ℕ) (o : Obs) : Prop :=
  ∀ p ∈ view o, ∃ w ∈ T.poles, H * dist p.1 w ≤ 1

namespace Charter

variable (c : Charter T H g r)
include c

lemma located_gap (ho : Located T H o) {p : ℂ × ℝ} (hp : p ∈ view o)
    (hd : 1 < H * ‖project p.1‖) :
    12 * r ≤ ‖project p.1‖ ∧ bump H p.1 = 0 := by
  obtain ⟨w,hw,h⟩ := ho p hp
  have l := project_lip p.1 w
  rw [project_left (pole_left hw)] at l
  have d := (mul_le_mul_of_nonneg_left l (Nat.cast_nonneg H)).trans h
  have hn : w ≠ 0 := by
    rintro rfl
    rw [dist_zero_right] at d
    linarith
  have k := le_of_mul_le_mul_left (d.trans c.wide) (by nlinarith [c.wide,c.pos])
  rw [dist_comm, dist_eq_norm_sub] at k
  have a : 12*r ≤ ‖project p.1‖ := by
    linarith [norm_le_norm_sub_add w (project p.1), c.sep hw hn, c.pos]
  exact ⟨a, bump_high (by linarith [c.wide, mul_le_mul_of_nonneg_left a (Nat.cast_nonneg H)])⟩

lemma located_aperture (ho : Located T H o) :
    closedBall 0 (3*r) ⊆ aperture H (view o) := by
  intro z hz
  rw [mem_closedBall_zero_iff] at hz
  exact ⟨by linarith [c.small], fun p hp hd => by linarith [(c.located_gap ho hp hd).1]⟩

variable {p : ℂ × ℝ}

private lemma ledger_sep (hp : p ∈ ledger T H N) (hn : p.1 ≠ 0) :
    16*r ≤ ‖project p.1‖ := by
  rw [project_left (ledger_left hp)]
  rcases ledger_mem hp with h|h
  · exact c.sep h hn
  exact c.small.trans (by simpa [h] using abs_re_le_norm p.1)

private lemma ledger_bump (hp : p ∈ ledger T H N) :
    bump H p.1 = pulse 0 p.1 := by
  unfold pulse
  split
  · apply bump_low
    rw [project_left (ledger_left hp), ← ‹0 = p.1›]
    simp
  apply bump_high
  linarith [mul_le_mul_of_nonneg_left (c.ledger_sep hp (Ne.symm ‹_›)) (Nat.cast_nonneg H), c.wide]

private lemma ledger_aperture (hz : ‖z‖ ≤ 3*r) :
    z ∈ aperture H (ledger T H N) := by
  refine ⟨by linarith [c.small], fun q hq hd => ?_⟩
  have hn : q.1 ≠ 0 := by
    intro h
    rw [project_left (ledger_left hq), h] at hd
    norm_num at hd
  linarith [c.pos, c.ledger_sep hq hn]

private lemma row_eval :
    T.A.rank * row H v 0 z +
      evalSum (ledger T H N) (fun w => (1 - bump H w) * row H v (project w) z) =
    primitive T H N v z := by
  rw [← ledger_center T H N]
  have mul (ps : Sheet) (x : ℝ) :
      evalSum ps (pulse 0) * x = evalSum ps (fun w => pulse 0 w * x) := by
    induction ps with
    | nil => simp [evalSum_nil]
    | cons _ _ ih => rw [evalSum_cons, evalSum_cons, add_mul, ih]; simp [mul_assoc]
  rw [mul, ← evalSum_add]
  refine evalSum_congr _ (fun q hq => ?_)
  rw [project_left (ledger_left hq), c.ledger_bump hq, pulse]
  split
  · rw [← ‹0 = q.1›]
    ring
  ring

lemma mass_read (s : Scale H N) (ho : Received T H 0 o) :
    |massRead H o - T.A.rank| ≤ 1/8 := by
  have h := ((Guard.error_bound ho.guard0 (N := N) (fun _ _ => rfl)
    s.bump_trial (by simp)).trans (s.noise (by decide))).trans s.static_small
  rw [seenList, evalSum_append, evalSum_view, evalSum_zero, add_zero] at h
  · have i := (abs_re_le_norm _).trans h
    rw [sub_re, eval_re] at i
    simp only [ofReal_re] at i
    rw [evalSum_congr _ (g := pulse 0) (fun q hq => c.ledger_bump hq),
      ledger_center] at i
    exact i
  · intro q hq
    exact ofReal_eq_zero.mpr (s.ring_high (ringPoles_re hq)).2

end Charter

theorem Ready.germ_true (s : Ready T H N v) (c : Charter T H g r)
    (hz : ‖z‖ ≤ 2*r) :
    ‖expression (tr T) H N v (ledger T H N) T.A.rank z - g z‖ ≤
      5 * H * fee H N := by
  let f := expression (tr T) H N v (ledger T H N) T.A.rank
  have e (w : ℂ) (hw : ‖w‖ < 3*r) :=
    s.expression_at (c.ledger_aperture (N := N) hw.le) (tr T) T.A.rank
  rw [norm_sub_rev]
  refine s.germ_error (f := g - f) (r := 3*r) (by linarith [c.small])
    (fun w hw => (c.normalized hw.le).1.sub (e w hw).1)
    (fun w hw => ?_) ?_ (by linarith [c.pos])
  · unfold f
    rw [Pi.sub_apply, sub_re, (e w hw).2, (c.normalized hw.le).2,
      potential, ← c.row_eval]
    ring
  unfold f
  rw [Pi.sub_apply, sub_im, expression_im, c.center, ofReal_im, sub_zero]

theorem Ready.germ_seen (s : Ready T H N v) (c : Charter T H g r)
    (ho : Received T H 0 o) (ht : ∀ m < N, t m = tr T m) (hz : ‖z‖ ≤ 2*r) :
    ‖expression t H N v (seenList t H N o) T.A.rank z - g z‖ ≤
      6 * H * fee H N := by
  let a := pageTerm t H N v (seenList t H N o) T.A.rank
  let b := pageTerm (tr T) H N v (ledger T H N) T.A.rank
  have d (w : ℂ) (hw : ‖w‖ ≤ 1) : ‖a w - b w‖ ≤ fee H N := by
    unfold a b
    rw [pageTerm, pageTerm, recoup_congr ht, sub_sub_sub_cancel_right,
      add_sub_add_left_eq_sub]
    exact ((Guard.error_bound ho.guard0 ht (s.side_trial (unit_hall hw))
      (by simp)).trans (s.noise (by decide))).trans s.static_fee
  have h : ‖(a z - (a 0).im * I) - (b z - (b 0).im * I)‖ ≤ fee H N + fee H N := by
    rw [sub_sub_sub_comm, ← sub_mul, ← ofReal_sub, ← sub_im]
    apply (norm_sub_le ..).trans
    rw [norm_mul, norm_I, mul_one, norm_real]
    exact add_le_add (d z (by linarith [c.small]))
      ((abs_im_le_norm _).trans (d 0 (by simp)))
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add h (s.germ_true c hz)).trans (by
      linarith [mul_le_mul_of_nonneg_right s.twoH (fee_nonneg H N)]))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman
