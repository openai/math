module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman.Contour
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman.Entire

/-!
# The weighted primitive on the continuation region

The weighted sum with multiplier 1 integrates explicitly.
Compare with the target potential through *all* singularities.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman

open Complex Filter InnerProductSpace
open BSD.P5.Behavior (twPartial)
open scoped Topology

def kernelE (v : ℂ → ℂ) (w z : ℂ) : ℝ :=
  regLog (fun x => v w - v x) z + (entire (v w - v z)).re

def row (H : ℕ) (v : ℂ → ℂ) (w z : ℂ) : ℝ :=
  χ H w * (kernelE v w z - kernelE v w H)

def primitive (T : Target) (H N : ℕ) (v : ℂ → ℂ) (z : ℂ) : ℝ :=
  evalSum (ledger T H N) (fun w => row H v w z)

lemma primitive_anchor (T : Target) (H N : ℕ) (v : ℂ → ℂ) :
    primitive T H N v H = 0 :=
  evalSum_zero _ _ (fun p _ => by simp [row])

variable {T : Target} {H N : ℕ} {v F : ℂ → ℂ} {z w : ℂ} {B : ℝ}

private lemma kernel_current (h : AnalyticAt ℂ v z) (hne : v w - v z ≠ 0) :
    Current (kernelE v w) z (deriv v z * exp (v w - v z) / (v z - v w)) := by
  have k : AnalyticAt ℂ (fun x => v w - v x) z := analyticAt_const.sub h
  have a := (regLog_current k hne).add (Current.re ((analytic_entire _).comp k))
  rw [deriv_comp _ (analytic_entire _).differentiableAt k.differentiableAt,
    deriv_const_sub] at a
  convert! a using 1
  rw [← neg_sub (v w) (v z), div_neg]
  field_simp
  linear_combination deriv v z * deriv_entire (v w - v z)

private lemma kernel_harmonic (h : AnalyticAt ℂ v w) (hn : deriv v w ≠ 0) :
    HarmonicAt (fun z => kernelE v w z - Real.log ‖z-w‖) w := by
  have k : AnalyticAt ℂ (fun x => v w - v x) w := analyticAt_const.sub h
  have l := regLog_zero k (sub_self _) (by rwa [deriv_const_sub, neg_ne_zero])
  convert! l.add ((analytic_entire _).comp k).harmonicAt_re using 1
  funext z
  simp only [kernelE, Pi.add_apply, Function.comp_apply]
  ring

lemma Stage.primitive_record (s : Stage H N v) (T : Target) :
    Record (fieldOfView H) (primitive T H N v)
      (weighted T H N v 1) (ledger T H N) := by
  refine Record.sheet _ _ (row H v) (fun w z => summand H v 1 z w) ?_
  intro p hp
  refine Record.single _ (fun hw => ?_) (fun z hz hn => ?_)
  · have hc := s.full_chi hw ((ledger_left hp).trans (by norm_num))
    simp only [row, hc, one_mul]
    have h := kernel_harmonic (s.analytic (s.inside hw)) (s.deriv_ne hw)
    convert! h.sub (harmonicAt_const (kernelE v p.1 H)) using 1
    funext z
    rw [Pi.sub_apply]
    ring
  · by_cases hc : χ H p.1 = 0
    · unfold row
      simp only [summand, hc, ofReal_zero, zero_mul, zero_div]
      exact Current.const _ _
    have h := kernel_current (s.analytic (s.inside hz))
      (sub_ne_zero.mpr (s.distinct (s.chi_win hc) (s.inside hz) hn.symm))
    convert! (h.sub (Current.const (kernelE v p.1 H) z)).smul (χ H p.1) using 1
    simp [summand, mul_assoc, mul_div_assoc]

def unitError (T : Target) (H N : ℕ) (v : ℂ → ℂ) : ℂ → ℂ :=
  twPartial (potential T N - primitive T H N v)

namespace Stage
variable (s : Stage H N v)
include s

lemma unitError_analytic (T : Target) :
    AnalyticOnNhd ℂ (unitError T H N v) (fieldOfView H) :=
  (s.view_record T).analytic_difference (s.primitive_record T)

lemma unitError_eq (hz : z ∈ fieldOfView H) (ha : Away (ledger T H N) z) :
    unitError T H N v z = Q T N z - weighted T H N v 1 z :=
  (((s.view_record T).current z hz ha).sub ((s.primitive_record T).current z hz ha)).value

end Stage

private def tilt (H : ℕ) (v F : ℂ → ℂ) (w z : ℂ) :=
  χ H w * dslope F (v w) (v z) * deriv v z * exp (v w - v z)

private lemma tilt_analytic (s : Stage H N v) (p : Multiplier F B) (w : ℂ)
    (hz : z ∈ fieldOfView H) : AnalyticAt ℂ (tilt H v F w) z := by
  have h := s.analytic (s.inside hz)
  have d := dslope_analytic (p.analytic (s.pos (s.inside hz))) (v w)
  exact ((analyticAt_const.mul (d.comp h)).mul h.deriv).mul
    ((analyticAt_const.sub h).cexp)

lemma evalSum_analytic {ps : Sheet} {f : ℂ → ℂ → ℂ}
    (h : ∀ p ∈ ps, AnalyticAt ℂ (f p.1) z) :
    AnalyticAt ℂ (fun z => evalSum ps (fun w => f w z)) z := by
  induction ps with
  | nil => exact analyticAt_const
  | cons p ps ih =>
    rw [List.forall_mem_cons] at h
    simp only [evalSum_cons, real_smul]
    exact (analyticAt_const.mul h.1).add (ih h.2)

/-- Extension for a general multiplier. -/
private lemma extension (s : Stage H N v) (p : Multiplier F B) (T : Target) :
    ∃ g, AnalyticOnNhd ℂ g (fieldOfView H) ∧
      ∀ z ∈ fieldOfView H, Away (ledger T H N) z →
        g z = F (v z) * Q T N z - weighted T H N v F z := by
  refine ⟨fun z => F (v z) * unitError T H N v z +
    evalSum (ledger T H N) (fun w => tilt H v F w z), ?_, ?_⟩
  · intro z hz
    have k := s.inside hz
    exact (((p.analytic (s.pos k)).comp (s.analytic k)).mul (s.unitError_analytic T z hz)).add
      (evalSum_analytic (fun q _ => tilt_analytic s p q.1 hz))
  intro z hz ha
  dsimp only
  rw [s.unitError_eq hz ha, mul_sub]
  suffices evalSum (ledger T H N) (fun w => tilt H v F w z) + weighted T H N v F z =
      F (v z) * weighted T H N v 1 z by rw [← this]; ring
  rw [weighted, weighted, ← evalSum_add, ← evalSum_mul]
  refine evalSum_congr _ (fun q hq => ?_)
  rw [tilt, summand, summand, Pi.one_apply]
  by_cases hc : χ H q.1 = 0
  · simp [hc]
  rw [dslope_of_ne _ (s.distinct (s.inside hz) (s.chi_win hc) (ha q hq)), slope_def_field]
  ring

namespace Ready

variable (s : Ready T H N v)
include s

private lemma ext_bound (p : Multiplier F B) {g : ℂ → ℂ} (hz : z ∈ fieldOfView H)
    (hg : AnalyticAt ℂ g z)
    (eq : ∀ w ∈ fieldOfView H, Away (ledger T H N) w →
      g w = F (v w) * Q T N w - weighted T H N v F w) :
    ‖g z‖ ≤ B * H^20 * Real.exp (-(v z).re) := by
  have c : ContinuousAt (fun w => B * H^20 * Real.exp (-(v w).re)) z := by
    have := (s.analytic (s.inside hz)).continuousAt
    fun_prop
  apply le_of_tendsto_of_tendsto
    (hg.continuousAt.norm.continuousWithinAt (s := {z}ᶜ)).tendsto
    c.continuousWithinAt.tendsto
  have h : ∀ᶠ w in 𝓝[≠] z, ∀ q ∈ ledger T H N, w ≠ q.1 := by
    refine (eventually_all_finite (List.finite_toSet _)).mpr fun q _ => ?_
    obtain rfl | hn := eq_or_ne z q.1
    · exact self_mem_nhdsWithin
    · exact mem_nhdsWithin_of_mem_nhds (eventually_ne_nhds hn)
  filter_upwards [h, mem_nhdsWithin_of_mem_nhds ((open_view H).mem_nhds hz)] with w a k
  rw [eq w k a]
  exact s.approximation p k a

/-- The weighted residue estimate through the singularities. -/
theorem residue_estimate (p : Multiplier F B) :
    ∃ g, AnalyticOnNhd ℂ g (fieldOfView H) ∧
      (∀ z ∈ fieldOfView H, Away (ledger T H N) z →
        g z = F (v z) * Q T N z - weighted T H N v F z) ∧
      (∀ z ∈ fieldOfView H, ‖g z‖ ≤ B * H^20 * Real.exp (-(v z).re)) := by
  obtain ⟨g,h,e⟩ := extension s.toStage p T
  exact ⟨g,h,e,fun z hz => s.ext_bound p hz (h z hz) e⟩

lemma unitError_bound (hz : z ∈ fieldOfView H) :
    ‖unitError T H N v z‖ ≤ H^20 * Real.exp (-(v z).re) := by
  rw [← one_mul ((H:ℝ)^20)]
  exact s.ext_bound Multiplier.one hz (s.unitError_analytic T z hz) (fun w hw ha =>
    by rw [Pi.one_apply, one_mul, s.unitError_eq hw ha])

end Ready

private lemma grad (f : ℂ → ℝ) (z : ℂ) : ‖fderiv ℝ f z‖ ≤ ‖twPartial f z‖ := by
  refine (fderiv ℝ f z).opNorm_le_bound (norm_nonneg _) (fun w => ?_)
  have e : fderiv ℝ f z w = (twPartial f z * w).re := by
    calc
      _ = fderiv ℝ f z (w.re • (1:ℂ) + w.im • I) := by simp [real_smul]
      _ = _ := by
        rw [map_add, map_smul, map_smul]
        simp [twPartial]
        ring
  rw [e, ← norm_mul]
  exact abs_re_le_norm _

def fee (H N : ℕ) : ℝ :=
  H^20 * Real.exp (-(κ * H - 30) * Real.log N)

lemma fee_nonneg (H N : ℕ) : 0 ≤ fee H N := by unfold fee; positivity

lemma hall_end (H : ℕ) : (H:ℂ) ∈ hall H := by
  simp [hall]
  linarith

private lemma convex_hall (H : ℕ) : Convex ℝ (hall H) := by
  unfold hall
  simp_rw [abs_le]
  exact (convex_halfSpace_ge reLm.isLinear _).inter
    ((convex_halfSpace_le reLm.isLinear _).inter
      ((convex_halfSpace_ge imLm.isLinear _).inter (convex_halfSpace_le imLm.isLinear _)))

namespace Ready

variable (s : Ready T H N v)
include s

private lemma fee_bound (hz : z ∈ hall H) : ‖unitError T H N v z‖ ≤ fee H N := by
  rw [fee, neg_mul]
  apply (s.unitError_bound (s.hall_view hz)).trans
  gcongr
  exact s.near hz

theorem primitive_error (hz : z ∈ hall H) :
    |potential T N z - primitive T H N v z| ≤ 4 * H * fee H N := by
  let d := potential T N - primitive T H N v
  have dh (w : ℂ) (hw : w ∈ hall H) : HarmonicAt d w :=
    (s.view_record T).difference (s.primitive_record T) (s.hall_view hw)
  have anchor : ‖d H‖ ≤ H * fee H N := by
    rw [Real.norm_eq_abs, show d H = _ from Pi.sub_apply _ _ _, primitive_anchor, sub_zero]
    refine s.anchor.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (Real.exp_le_exp.mpr (show (1-H) * Real.log N ≤
      -(κ * H - 30) * Real.log N from mul_le_mul_of_nonneg_right ?_ s.logPos.le)).trans
      (le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ (by linarith [s.big])))
    linarith [mul_le_mul_of_nonneg_right κ_bounds.2 s.posH.le]
  have h := (convex_hall H).norm_image_sub_le_of_norm_fderiv_le
    (fun w hw => (dh w hw).1.differentiableAt two_ne_zero)
    (fun w hw => (grad _ _).trans (s.fee_bound hw)) (hall_end H) hz
  change ‖d z‖ ≤ _
  apply (norm_le_norm_sub_add (d z) (d H)).trans
  rw [show 4 * H * fee H N = fee H N * (3 * H) + H * fee H N by ring]
  refine add_le_add (h.trans (mul_le_mul_of_nonneg_left ?_ (fee_nonneg ..))) anchor
  apply (norm_sub_le ..).trans
  rw [norm_natCast]
  obtain ⟨a,b,c⟩ := hz
  have r : |z.re| ≤ (H:ℝ) + 1 := abs_le.mpr ⟨by linarith [s.big],b⟩
  linarith [norm_le_abs_re_add_abs_im z, s.big]

/-- Complex version, for use on the regular germ. Normalize the
imaginary error at zero. -/
lemma germ_error {f : ℂ → ℂ} {r : ℝ} (hr : r ≤ 1)
    (hh : ∀ w, ‖w‖ < r → AnalyticAt ℂ f w)
    (he : ∀ w, ‖w‖ < r → (f w).re = potential T N w - primitive T H N v w)
    (hi : (f 0).im = 0) (hz : ‖z‖ < r) :
    ‖f z‖ ≤ 5 * H * fee H N := by
  have h (w : ℂ) (hw : w ∈ Metric.ball (0:ℂ) r) : ‖deriv f w‖ ≤ fee H N := by
    have eq : potential T N - primitive T H N v =ᶠ[𝓝 w] (fun x => (f x).re) :=
      (Metric.isOpen_ball.eventually_mem hw).mono
        (fun x hx => (he x (mem_ball_zero_iff.mp hx)).symm)
    rw [mem_ball_zero_iff] at hw
    rw [← ((Current.re (hh w hw)).congr eq).value]
    exact s.fee_bound (unit_hall (hw.le.trans hr))
  have hr0 : 0 < r := lt_of_le_of_lt (norm_nonneg _) hz
  have k := (convex_ball ..).norm_image_sub_le_of_norm_deriv_le
    (fun w hw => (hh w (mem_ball_zero_iff.mp hw)).differentiableAt) h
    (Metric.mem_ball_self hr0) (mem_ball_zero_iff.mpr hz)
  have n : ‖f 0‖ ≤ 4 * H * fee H N := by
    rw [show f 0 = ((f 0).re:ℂ) from Complex.ext rfl hi, norm_real,
      Real.norm_eq_abs, he 0 (by simpa)]
    exact s.primitive_error (unit_hall (by simp))
  rw [sub_zero] at k
  linarith [norm_le_norm_sub_add (f z) (f 0),
    mul_le_mul_of_nonneg_left (show ‖z‖ ≤ (H:ℝ) by linarith [s.big]) (fee_nonneg H N)]

end Ready
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman
