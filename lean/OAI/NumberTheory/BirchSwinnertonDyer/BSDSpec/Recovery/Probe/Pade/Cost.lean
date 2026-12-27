module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Pade.Late.Field
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Bound
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Pole removal budget

A linear bound on pole counts up to a given radius pays for simultaneous
pole removal on the trial disk, normalizing in the east sector.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Pade
open Late Finset Filter Real MeasureTheory Metric

def sites (T : Target) (r : ℝ) : Finset ℂ :=
  (T.spectrum.finite r).toFinset

def shield (F : Finset ℂ) (z x : ℂ) : ℂ :=
  ∏ p ∈ F, ((x-p)/(z-p))

variable {T : Target} {F : Finset ℂ} {p z : ℂ} {r : ℝ} {b t : ℕ}

lemma mem_sites : p ∈ sites T r ↔ ‖p‖ ≤ r ∧ p ∈ T.poles := by
  simp [sites]

lemma count_sites : ((sites T r).card : ℝ) = T.count r := by
  rw [sites, Target.count, Set.ncard_eq_toFinset_card _ (T.spectrum.finite r)]

private lemma avoids (hz : East z) : z ∉ T.poles := by
  intro hp
  have : 1/2 < z.re := by linarith only [hz.1]
  exact Set.disjoint_left.mp T.spectrum.avoids hp this

private lemma far (hz : East z) (hp : p ∈ T.poles) :
    max 1 ‖p‖ ≤ 4 * ‖z-p‖ := by
  have re : p.re ≤ 1/2 := le_of_not_gt fun h =>
    Set.disjoint_left.mp T.spectrum.avoids hp h
  have rr := Complex.re_le_norm (z-p)
  rw [Complex.sub_re] at rr
  have nz : ‖z‖ ≤ 2 * z.re := by
    refine (Complex.norm_le_abs_re_add_abs_im ..).trans ?_
    rw [abs_of_pos (by linarith only [hz.1]), two_mul]
    gcongr
    exact hz.2
  refine max_le (by linarith only [hz.1, rr, re]) ?_
  calc
    _ ≤ ‖z‖ + ‖z-p‖ := by simpa using norm_sub_le z (z-p)
    _ ≤ _ := by linarith only [nz, rr, re, hz.1]

private lemma budget {R L : ℝ} (hR : 1 ≤ R) (hL : 0 ≤ L)
    (hs : F ⊆ sites T R)
    (h : ∀ r : ℝ, 1 ≤ r → r ≤ R → T.count r ≤ r*L) :
    ∑ p ∈ F, log (R / max 1 ‖p‖) ≤ R*L := by
  have R0 : 0 < R := zero_lt_one.trans_le hR
  let g (p : ℂ) : ℝ → ℝ :=
    (Set.Ioc (max 1 ‖p‖) R).indicator (fun x => x⁻¹)
  have gi (p) : IntegrableOn (g p) (Set.Ioc 1 R) := by
    have c : ContinuousOn (fun x : ℝ => x⁻¹) (Set.Icc 1 R) :=
      continuousOn_id.inv₀ fun x hx => (zero_lt_one.trans_le hx.1).ne'
    exact (c.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator measurableSet_Ioc
  have val (p) (hp : p ∈ F) :
      ∫ x in Set.Ioc 1 R, g p x = log (R / max 1 ‖p‖) := by
    have m := (mem_sites.mp (hs hp)).1
    unfold g
    rw [setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_self_of_subset_right (Set.Ioc_subset_Ioc_left (le_max_left ..)),
      ← intervalIntegral.integral_of_le (max_le hR m),
      integral_inv_of_pos (zero_lt_one.trans_le (le_max_left ..)) R0]
  have le (x) (hx : x ∈ Set.Ioc 1 R) :
      ∑ p ∈ F, g p x ≤ L := by
    classical
    simp only [g, Set.indicator_apply]
    rw [← sum_filter, sum_const, nsmul_eq_mul, ← div_eq_mul_inv,
      div_le_iff₀' (zero_lt_one.trans hx.1)]
    apply le_trans _ (h x hx.1.le hx.2)
    rw [← count_sites]
    apply Nat.cast_le.mpr
    apply card_le_card
    intro p hp
    obtain ⟨hp, hx⟩ := mem_filter.mp hp
    exact mem_sites.mpr
      ⟨(le_max_right ..).trans hx.1.le, (mem_sites.mp (hs hp)).2⟩
  calc
    _ = ∫ x in Set.Ioc 1 R, ∑ p ∈ F, g p x := by
      rw [integral_finsetSum _ (fun p _ => gi p)]
      exact (sum_congr rfl val).symm
    _ ≤ ∫ _ in Set.Ioc 1 R, L :=
      setIntegral_mono_on (integrable_finsetSum _ (fun p _ => gi p))
        (integrableOn_const (by simp)) measurableSet_Ioc le
    _ ≤ _ := by
      rw [← intervalIntegral.integral_of_le hR, intervalIntegral.integral_const, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) hL

private lemma factor (hz : East z) {R : ℝ} (hR : 1 ≤ R)
    (hp : p ∈ sites T (R/16)) {x : ℂ} (hx : ‖x‖ ≤ R/16) :
    ‖(x-p)/(z-p)‖ ≤ Real.exp (log (R/max 1 ‖p‖)) := by
  have R0 : 0 < R := by linarith
  have m0 : 0 < max 1 ‖p‖ := by positivity
  obtain ⟨hpn, hp⟩ := mem_sites.mp hp
  rw [norm_div, Real.exp_log (by positivity)]
  calc
    _ ≤ (R/4)/(max 1 ‖p‖/4) := div_le_div₀ (by positivity)
      (by linarith only [hx, hpn, norm_sub_le x p, R0])
      (by positivity) (by linarith only [far hz hp])
    _ = _ := by field_simp

def radius (t : ℕ) : ℝ := D*t/16

lemma radius_eq (t) : radius t = 4 * (scale (32*t) : ℝ) := by
  unfold radius D scale center
  push_cast
  ring

lemma shield_bound (hb : 2 ≤ b) (ht : 0 < t) (budget' : Funded T b t)
    (hz : East z) (x : ℂ) (hx : ‖x‖ ≤ radius t) :
    ‖shield (sites T (radius t)) z x‖ ≤ Real.exp (width b t / 4) := by
  let F := sites T (radius t)
  have t1 : (1:ℝ) ≤ t := by exact_mod_cast show 1 ≤ t by omega
  let R := D*t
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le (by unfold D; norm_num) t1
  have logb := log_nonneg (by exact_mod_cast show 1 ≤ b by omega : (1:ℝ) ≤ b)
  let cost (p : ℂ) := log (R/max 1 ‖p‖)
  have d := Dpos
  have fs : F ⊆ sites T R := by
    intro p hp
    obtain ⟨a, pole⟩ := mem_sites.mp hp
    change ‖p‖ ≤ R/16 at a
    exact mem_sites.mpr ⟨by linarith only [a, hR], pole⟩
  have main := budget hR (L := log b / (16*D)) (by positivity) fs budget'
  unfold shield
  rw [norm_prod]
  apply le_trans (b := ∏ p ∈ F, Real.exp (cost p))
  · exact prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun _ hp => factor hz hR hp hx)
  rw [← Real.exp_sum, Real.exp_le_exp]
  apply main.trans
  have e : R * (log b / (16 * D)) = log b * t / 16 := by
    unfold R
    field_simp
  rw [e, width]
  linarith only [mul_nonneg logb (Nat.cast_nonneg t)]

open scoped Topology

lemma shield_an (F : Finset ℂ) (z x : ℂ) :
    AnalyticAt ℂ (shield F z) x := by
  unfold shield
  simp only [div_eq_mul_inv]
  exact analyticAt_fun_prod _ fun _ _ =>
    (analyticAt_id.sub analyticAt_const).mul analyticAt_const

def cargo (T : Target) (F : Finset ℂ) (z x : ℂ) : ℂ :=
  if x ∈ F then (T.m x : ℂ)/(z-x)*shield (F.erase x) z x
  else shield F z x * T.Q x

lemma cargo_off {x : ℂ} (hx : x ∉ F) :
    cargo T F z =ᶠ[𝓝 x] fun w => shield F z w * T.Q w := by
  filter_upwards [F.finite_toSet.isClosed.isOpen_compl.mem_nhds hx] with y hy
  exact ite_eq_right hy

lemma cargo_an (T : Target) (z : ℂ) (r : ℝ) :
    AnalyticOnNhd ℂ (cargo T (sites T r) z) (ball 0 r) := by
  let F := sites T r
  have an (x : ℂ) (hx : x ∈ ball 0 r) (notin : x ∉ F) :
      AnalyticAt ℂ (cargo T F z) x := by
    have : x ∉ T.poles := fun h =>
      notin (mem_sites.mpr ⟨(mem_ball_zero_iff.mp hx).le, h⟩)
    exact ((shield_an ..).mul (T.spectrum.analytic x this)).congr
      (cargo_off notin).symm
  intro p hp
  by_cases hin : p ∈ F
  · have erase : p ∉ F.erase p := notMem_erase _ _
    have ev : ∀ᶠ w in 𝓝[≠] p, w ∈ ball 0 r ∧ w ∉ F := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hp),
        mem_nhdsWithin_of_mem_nhds
          ((F.erase p).finite_toSet.isClosed.isOpen_compl.mem_nhds erase),
        self_mem_nhdsWithin]
        with w hw he ne
      exact ⟨hw, fun h => he (mem_erase.mpr ⟨ne, h⟩)⟩
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    · filter_upwards [ev] with w hw
      exact (an w hw.1 hw.2).differentiableAt
    · apply continuousWithinAt_compl_self.mp
      have val : cargo T F z p = (T.m p : ℂ)/(z-p)*shield (F.erase p) z p :=
        ite_eq_left hin
      rw [ContinuousWithinAt, val]
      apply (((T.spectrum.residue p).div_const _).mul
        ((shield_an ..).continuousAt.continuousWithinAt)).congr'
      filter_upwards [ev] with w hw
      rw [(cargo_off hw.2).self_of_nhds]
      dsimp only [shield]
      rw [← mul_prod_erase _ _ hin]
      ring
  · exact an p hp hin

open MeasureTheory

private lemma cargo_norm {z x : ℂ} {A K : ℝ} (hx : ‖x‖+1 < r)
    (A0 : 0 < A)
    (area : (∫ w in closedBall 0 r, ‖T.Q w‖) ≤ π * K * r^3)
    (sh : ∀ y, ‖y‖ ≤ r → ‖shield (sites T r) z y‖ ≤ A) :
    ‖cargo T (sites T r) z x‖ ≤ A * (K * r^3) := by
  let F := sites T r
  let g := cargo T F z
  have sub : closedBall x 1 ⊆ ball 0 r :=
    closedBall_subset_ball' (by rw [dist_zero_right]; linarith)
  have ha : AnalyticOnNhd ℂ g (closedBall x 1) :=
    (cargo_an T z r).mono sub
  have hi : IntegrableOn (fun w => ‖T.Q w‖) (closedBall 0 r) :=
    (T.spectrum.integrable.integrableOn_isCompact (isCompact_closedBall ..)).norm
  have qi := (hi.mono_set (sub.trans ball_subset_closedBall)).const_mul A
  have le : ∀ᵐ w ∂(volume.restrict (closedBall x 1)), ‖g w‖ ≤ A * ‖T.Q w‖ := by
    have avoid : ∀ᵐ w ∂(volume.restrict (closedBall x 1)), w ∉ F := by
      simp only [ae_iff, not_not]
      exact F.finite_toSet.measure_zero _
    filter_upwards [avoid, ae_restrict_mem measurableSet_closedBall] with w hw hw'
    unfold g
    rw [(cargo_off hw).self_of_nhds, norm_mul]
    exact mul_le_mul_of_nonneg_right (sh w (mem_ball_zero_iff.mp (sub hw')).le)
      (norm_nonneg _)
  apply (Probe.analytic_bound zero_lt_one ha).trans
  rw [one_pow, mul_one, div_le_iff₀ pi_pos]
  apply (integral_mono_ae
    (ha.continuousOn.integrableOn_compact (isCompact_closedBall ..)).norm qi le).trans
  rw [integral_const_mul]
  have q := setIntegral_mono_set hi
    (.of_forall fun w => norm_nonneg _)
    (.of_forall fun _ h => sub.trans ball_subset_closedBall h)
  exact (mul_le_mul_of_nonneg_left (q.trans area) A0.le).trans_eq (by ring)

private lemma absorb (K : ℝ) :
    ∀ᶠ b : ℕ in atTop, ∀ t, start b ≤ t → t ≤ b →
      Real.exp (width b t / 4) * (K * radius t ^ 3) ≤ Real.exp (width b t) := by
  let a : ℝ := D/16
  filter_upwards [tendsto_start.eventually (eventually_ge_atTop 16),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (K * a ^ 3))]
    with b hb kc t tlo thi
  have a0 : 0 < a := div_pos Dpos (by norm_num)
  have t16 : (16:ℝ) ≤ t := by exact_mod_cast hb.trans tlo
  have tb : (t:ℝ) ≤ b := by exact_mod_cast thi
  have b1 : (1:ℝ) ≤ b := by linarith
  have b0 : (0:ℝ) < b := zero_lt_one.trans_le b1
  have e : radius t = a * t := by unfold radius a; ring
  have pow : K * radius t ^ 3 ≤ (b:ℝ)^4 := by
    rw [e, mul_pow, ← mul_assoc]
    nth_rw 1 [show (b:ℝ)^4 = b * (b:ℝ)^3 by ring]
    gcongr
  apply (mul_le_mul_of_nonneg_left pow (by positivity)).trans
  rw [← Real.exp_log (pow_pos b0 4), log_pow, ← Real.exp_add, Real.exp_le_exp, width]
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_left t16 (log_nonneg b1), log_nonneg b1]

lemma shield_self {z : ℂ} (h : z ∉ F) : shield F z z = 1 :=
  prod_eq_one (fun _ hp => div_self (sub_ne_zero.mpr (by rintro rfl; contradiction)))

lemma funded_trial (T : Target) :
    ∀ᶠ b : ℕ in atTop, ∀ t, start b ≤ t → t ≤ b → Funded T b t →
      ∀ v, East (chart (32*t) (center (32*t)) v) → ‖v‖ ≤ (2^16)⁻¹ →
      ∀ a, (∀ k < bits b (32*t), ‖a k - jc (fun x => T.Q (chart (32*t) (center (32*t)) x)) k‖ ≤
        B (bits b (32*t)) (-32)) →
        ‖trial (bits b (32*t)) a v - T.Q (chart (32*t) (center (32*t)) v)‖ ≤ B (bits b (32*t)) (-4) := by
  obtain ⟨K, _, area⟩ := T.area_bound
  filter_upwards [eventually_ge_atTop 2, tendsto_start.eventually (eventually_gt_atTop 0),
    absorb K]
    with b b2 st fee t lo hi ht v hv small a approx
  let Z := chart (32*t) (center (32*t))
  let z := Z v
  let r := radius t
  let F := sites T r
  have t0 := st.trans_le lo
  have tpos : 0 < 32*t := by omega
  have c1 : (1:ℝ) ≤ center (32*t) := by
    unfold center
    exact_mod_cast show 1 ≤ 512*(32*t) by omega
  have cs : (center (32*t) : ℝ) ≤ scale (32*t) := by
    exact_mod_cast Nat.le_mul_of_pos_left (center (32*t)) (show 0 < 2^20 by norm_num)
  have r1 : 1 ≤ r := by unfold r; rw [radius_eq]; linarith only [cs, c1]
  have dom (x : ℂ) (hx : x ∈ closedBall 0 1) : ‖Z x‖+1 < r := by
    have n : ‖Z x‖ ≤ (center (32*t) : ℝ) + scale (32*t) := by
      apply (norm_add_le ..).trans
      rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]
      gcongr
      exact mul_le_of_le_one_right (by positivity) (mem_closedBall_zero_iff.mp hx)
    unfold r; rw [radius_eq]; linarith only [cs, c1, n]
  have inside (x : ℂ) (hx : x ∈ closedBall 0 1) : ‖Z x‖ < r := by
    linarith only [dom x hx]

  have e : Real.exp (width b t) ≤ B (bits b (32*t)) 1 := by
    apply (exp_width b2 t).trans
    rw [B_one, B_one]
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (by omega))
  have sh := shield_bound b2 t0 ht hv
  have h_small : Small (bits b (32*t)) 1 (fun x => cargo T F z (Z x)) := by
    constructor
    · intro x hx
      exact (cargo_an T z r _ (mem_ball_zero_iff.mpr (inside x hx))).comp (chart_an ..)
    · intro x hx
      exact (cargo_norm (dom x hx) (exp_pos _) (area r r1) sh).trans
        ((fee t lo hi).trans e)
  have t_small : Small (bits b (32*t)) 1 (fun x => shield F z (Z x)) := by
    constructor
    · intro x _
      exact (shield_an ..).comp (chart_an ..)
    · intro x hx
      apply (sh _ (inside x hx).le).trans
      apply le_trans _ e
      have : 0 ≤ width b t :=
        div_nonneg (mul_nonneg (log_nonneg (by exact_mod_cast show 1 ≤ b by omega))
          (by positivity)) (by positivity)
      exact Real.exp_le_exp.mpr (by linarith only [this])
  have off : z ∉ F := fun hx => avoids hv (mem_sites.mp hx).2
  have ret : T.Q z = cargo T F z z := by simp [cargo, off, shield_self off]
  rw [ret]
  apply trial_bound (bits_pos b2 tpos) small (chart_Q_zero T _ tpos _ (by simp))
    approx t_small h_small (shield_self off)
  have hz0 : Z 0 ∉ F := by
    have z0 : 1/2 < (Z 0).re := by simp [Z, chart]; linarith only [c1]
    exact fun hx => Set.disjoint_left.mp T.spectrum.avoids (mem_sites.mp hx).2 z0
  exact (cargo_off hz0).comp_tendsto (chart_an ..).continuousAt

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Pade
