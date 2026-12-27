module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Pixels.Clusters
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Center.Every
import Mathlib.MeasureTheory.Integral.Layercake


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Pixels

open Set Filter Choir MeasureTheory Center
open scoped Topology

namespace Distances

open Real

/-! ### The smallest box scale

Use $R=C\log\log Y/\log\log\log Y$ with a sufficient constant C.
-/

def thin (Y : ℝ) := 400000 * log (log Y) / log (log (log Y))

lemma triple : Tendsto (fun Y => log (log (log Y))) atTop atTop :=
  tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_log_atTop)

lemma double : Tendsto (fun Y => log (log Y)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_log_atTop

lemma thin_lower : ∀ᶠ Y in atTop, √(log (log Y)) ≤ thin Y := by
  filter_upwards [double.eventually (eventually_gt_atTop 0),
    triple.eventually (eventually_gt_atTop 0)] with Y p q
  set x := log (log Y)
  change √x ≤ 400000 * x / log x
  have h : log x ≤ 2 * √x := by
    rw [← div_le_iff₀' two_pos, ← log_sqrt p.le]
    exact log_le_self (sqrt_nonneg _)
  apply (le_div_iff₀ q).mpr
  refine (mul_le_mul_of_nonneg_left h (sqrt_nonneg _)).trans ?_
  rw [mul_left_comm, mul_self_sqrt p.le]
  exact mul_le_mul_of_nonneg_right (by norm_num) p.le

lemma thin_tendsto : Tendsto thin atTop atTop :=
  tendsto_atTop_mono' _ thin_lower (tendsto_sqrt_atTop.comp double)

lemma log_twice {x y : ℝ} (hx : 3 ≤ x) (hy : 0 < y) (h : y ≤ 3*x) :
    log y ≤ 2 * log x := by
  have p : 0 < x := by linarith
  rw [two_mul, ← log_mul p.ne' p.ne']
  exact log_le_log hy (h.trans (mul_le_mul_of_nonneg_right hx p.le))

lemma thin_box {B ε : ℝ} (bp : 0 < B) (ep : 0 < ε) :
    ∀ᶠ Y in atTop, Eligible (thin Y) Y ∧ depth B (thin Y) Y + thin Y ≤ ε * log Y := by
  filter_upwards [thin_tendsto.eventually eventually_wide,
    thin_lower, eventually_ge_atTop 3, tendsto_log_atTop.eventually (eventually_ge_atTop 3),
    double.eventually (eventually_ge_atTop 1), triple.eventually (eventually_ge_atTop 400000),
    tendsto_log_atTop.eventually
      (isLittleO_log_id_atTop.bound (by positivity : 0 < ε / (3*B+1)))]
    with Y hw lower hY hm hn hx little
  have mp : 0 < log Y := by linarith
  have np : 0 < log (log Y) := by linarith
  have xp : 0 < log (log (log Y)) := by linarith
  have yp : 0 < Y := by linarith
  have up : thin Y ≤ log (log Y) := (div_le_iff₀' xp).mpr
    (mul_le_mul_of_nonneg_right hx np.le)
  have up' := up.trans ((log_le_self mp.le).trans (log_le_self yp.le))
  have rp := hw.Rpos
  have u : m (thin Y) Y ≤ 2 * log Y := log_twice hY (by positivity)
    (by rw [abs_of_pos yp]; linarith only [up',hY])
  have v : log (m (thin Y) Y) ≤ 2 * log (log Y) :=
    log_twice hm (hw.mpos _) (u.trans (by gcongr; norm_num))
  constructor
  · have half := log_le_log (sqrt_pos_of_pos np) lower
    rw [log_sqrt np.le] at half
    unfold Eligible
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left v (by norm_num)
      _ = thin Y * (log (log (log Y)) / 2) := by unfold thin; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left half rp.le
  · have lr := (by norm_num : (1:ℝ) ≤ 100).trans hw.logR
    have b : beta (thin Y) Y ≤ 3*log (log Y) := by
      rw [beta, log_div (hw.mpos _).ne' hw.logRpos.ne']
      linarith only [v, hn, log_nonneg lr]
    have small : log (log Y) ≤ (ε * log Y) / (3*B+1) := by
      simpa [abs_of_pos mp, abs_of_pos np, div_mul_eq_mul_div] using little
    calc
      _ ≤ B * (3*log (log Y)) + log (log Y) := add_le_add
        ((div_le_self (mul_nonneg bp.le (hw.beta_pos _).le) lr).trans
          (mul_le_mul_of_nonneg_left b bp.le)) up
      _ ≤ _ := by linarith only [(le_div_iff₀ (by positivity)).mp small]

variable {I : Type} [Fintype I] {X : I → Voice} {a : I → ℂ} {k : ℕ}

lemma via {y r : ℝ} {W : Set ℂ}
    (sub : W ⊆ Metric.closedBall (Complex.I*y) r)
    (h : k ≤ spots W (mix X a)) :
    r ∈ radii (mix X a) k y :=
  h.trans (Set.ncard_le_ncard (inter_subset_inter_left _ sub)
    (mix_compact X a _ (isCompact_closedBall ..)))

lemma cap (ha : 0 < h X a) (k : ℕ) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ y in atTop, ε * log y ∈ radii (mix X a) k y := by
  obtain ⟨r,hr⟩ := every.recovery
  obtain ⟨B,hB,δ,dp,h⟩ :=
    ((eventually_ge_atTop 1).and (hr I X 1 1 le_rfl zero_lt_one)).exists
  filter_upwards [thin_tendsto.eventually h, thin_box (zero_lt_one.trans_le hB) ep,
    thin_tendsto.eventually eventually_wide,
    thin_tendsto.eventually (eventually_ge_atTop ((k:ℝ) / δ))]
    with y good small hw size
  apply via ((box_ball ..).trans (Metric.closedBall_subset_closedBall small.2))
  apply Nat.cast_le (α := ℝ) |>.mp
  refine le_trans ?_ (((good y small.1).counts a ha).total)
  exact ((div_le_iff₀' dp).mp size).trans (le_mul_of_one_le_right
    (mul_nonneg dp.le hw.Rpos.le) ((by norm_num : (1:ℝ) ≤ 100).trans hw.logR))

lemma shift {y r : ℝ} (hr : r ∈ radii (mix X a) k y) (x : ℝ) :
    r + dist x y ∈ radii (mix X a) k x := by
  refine via (fun z hz => (dist_triangle z (Complex.I*y) (Complex.I*x)).trans
    (add_le_add hz ?_)) hr
  rw [dist_comm x y, dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_I, one_mul,
    ← Complex.ofReal_sub, Complex.norm_real, dist_eq_norm]

lemma radius_nonneg {y r : ℝ} (hk : k ≠ 0) (hr : r ∈ radii (mix X a) k y) : 0 ≤ r := by
  have h : 0 < (Metric.closedBall (Complex.I*y) r ∩ Function.support (mix X a)).ncard :=
    (Nat.pos_of_ne_zero hk).trans_le hr
  obtain ⟨z,hz,-⟩ := Set.nonempty_of_ncard_ne_zero h.ne'
  exact dist_nonneg.trans hz

lemma least (ha : 0 < h X a) (hk : k ≠ 0) (y : ℝ) :
    IsLeast (radii (mix X a) k y) (gap (mix X a) k y) := by
  obtain ⟨x,hx⟩ := (cap ha k zero_lt_one).exists
  let R := radii (mix X a) k y
  have ne : R.Nonempty := ⟨_, shift hx y⟩
  have bd : BddBelow R := ⟨0, fun _ hr => radius_nonneg hk hr⟩
  refine ⟨?_,fun _ hr => csInf_le bd hr⟩
  let S r := Metric.closedBall (Complex.I*y) r ∩ Function.support (mix X a)
  have fin (r) : (S r).Finite := mix_compact X a _ (isCompact_closedBall ..)
  have mono : Monotone S := fun _ _ h =>
    inter_subset_inter_left _ (Metric.closedBall_subset_closedBall h)
  have wf := InvImage.wf (fun r => (S r).ncard) wellFounded_lt
  let r := wf.min R ne
  have h : k ≤ (S r).ncard := wf.min_mem R ne
  have sub (t) (ht : t ∈ R) : S r ⊆ S t := by
    rcases le_total r t with l|l
    · exact mono l
    · exact (Set.eq_of_subset_of_ncard_le (mono l)
        (le_of_not_gt (wf.not_lt_min R ht)) (fin r)).symm.subset
  exact h.trans (Set.ncard_le_ncard
    (fun _ hz => ⟨le_csInf ne (fun t ht => (sub t ht hz).1), hz.2⟩) (fin (sInf R)))

lemma continuous_gap (ha : 0 < h X a) (hk : k ≠ 0) : Continuous (gap (mix X a) k) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul (fun x y => ?_))
  rw [Real.dist_eq, NNReal.coe_one, one_mul, abs_sub_le_iff]
  constructor
  · exact (sub_le_iff_le_add').mpr ((least ha hk x).2 (shift (least ha hk y).1 x))
  · rw [dist_comm]
    exact (sub_le_iff_le_add').mpr ((least ha hk y).2 (shift (least ha hk x).1 y))

/-! ### Integrating the tails -/

lemma cake {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ} {K : ℝ}
    (int : Integrable f μ) (nn : 0 ≤ᵐ[μ] f) (kp : 0 ≤ K)
    (tail : ∀ t, 1 < t → μ.real {y | t < f y} ≤ K * t ^ (-2 : ℝ)) :
    ∫ y, f y ∂μ ≤ 1 + K := by
  let g t := μ.real {y | t < f y}
  rw [int.integral_eq_integral_meas_lt nn]
  by_cases h : IntegrableOn g (Ioi 0)
  swap
  · rw [integral_undef h]
    positivity
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ), setIntegral_union
    (disjoint_left.mpr (fun t ht h' => ht.2.not_gt h')) measurableSet_Ioi
    (h.mono_set Ioc_subset_Ioi_self) (h.mono_set (Ioi_subset_Ioi zero_le_one))]
  apply add_le_add
  · refine (integral_mono_of_nonneg (Eventually.of_forall (fun _ => measureReal_nonneg))
      (integrable_const 1) (Eventually.of_forall (fun t => measureReal_le_one))).trans ?_
    simp
  · have hp : (-2:ℝ) < -1 := by norm_num
    refine (integral_mono_of_nonneg (Eventually.of_forall (fun _ => measureReal_nonneg))
      ((integrableOn_Ioi_rpow_of_lt hp zero_lt_one).const_mul K)
      ((ae_restrict_mem measurableSet_Ioi).mono tail)).trans ?_
    rw [integral_const_mul, integral_Ioi_rpow_of_lt hp zero_lt_one]
    norm_num

lemma moment_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {Z : ℝ → ℝ} {p q L K : ℝ}
    (meas : Measurable Z) (nn : ∀ y, 0 ≤ Z y)
    (hp : 0 < p) (hq : 2*p < q) (hl : 1 ≤ L) (kp : 0 ≤ K)
    (bd : ∀ᵐ y ∂μ, Z y ≤ L^2)
    (tail : ∀ D ∈ Icc 1 L, μ.real {y | D < Z y} ≤ K * D ^ (-q)) :
    (∫ y, Z y ^ p ∂μ) ≤ 1 + K + K := by
  have lp := zero_lt_one.trans_le hl
  let f y := min (Z y) L ^ p
  have mn (y) : 0 ≤ min (Z y) L := le_min (nn y) lp.le
  have pos (y) : 0 ≤ f y := rpow_nonneg (mn _) _
  have int : Integrable f μ := by
    have : Measurable f := by unfold f; fun_prop
    refine Integrable.of_bound this.aestronglyMeasurable (L^p)
      (Eventually.of_forall (fun y => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (pos _)]
    exact rpow_le_rpow (mn _) (min_le_right ..) hp.le
  let E := {y | L < Z y}
  have hE : MeasurableSet E := measurableSet_lt measurable_const meas
  let k := (L^2)^p
  have ik := (integrable_const (μ := μ) k).indicator hE
  refine (integral_mono_of_nonneg (Eventually.of_forall (fun y => rpow_nonneg (nn y) _))
    (int.add ik) ?_).trans ?_
  · filter_upwards [bd] with y hy
    rw [Pi.add_apply]
    by_cases h : y ∈ E
    · rw [indicator_of_mem h]
      exact (rpow_le_rpow (nn y) hy hp.le).trans (le_add_of_nonneg_left (pos y))
    · rw [indicator_of_notMem h, add_zero, show f y = min (Z y) L ^ p from rfl, min_eq_left (le_of_not_gt h)]
  rw [integral_add' int ik, integral_indicator_const _ hE, smul_eq_mul]
  apply add_le_add
  · apply cake int (Eventually.of_forall pos) kp
    intro t ht
    have tp := zero_lt_one.trans ht
    let D := t ^ p⁻¹
    have dp : 1 ≤ D := one_le_rpow ht.le (by positivity)
    have point (y) (hy : t < f y) : D < Z y ∧ D < L :=
      lt_min_iff.mp ((rpow_inv_lt_iff_of_pos tp.le (mn _) hp).mpr hy)
    by_cases hd : D ≤ L
    · refine (measureReal_mono (show {y | t < f y} ⊆ {y | D < Z y} from
        fun y hy => (point y hy).1)).trans ((tail D ⟨dp,hd⟩).trans ?_)
      rw [show D = t ^ p⁻¹ from rfl, ← rpow_mul tp.le]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le ht.le
        ((inv_mul_le_iff₀ hp).mpr (by linarith only [hq]))) kp
    · have : {y | t < f y} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        (fun y hy => hd (point y hy).2.le)
      rw [this, measureReal_empty]
      positivity
  · have eq : k = L^(2*p) := by simpa [k] using (rpow_natCast_mul lp.le 2 p).symm
    rw [eq]
    refine (mul_le_mul_of_nonneg_right (tail L ⟨hl,le_rfl⟩) (by positivity)).trans ?_
    rw [mul_assoc, ← rpow_add lp]
    exact mul_le_of_le_one_right kp (rpow_le_one_of_one_le_of_nonpos hl (by linarith only [hq]))

/-- Work in units L/2 instead of log T (constant factor). -/
def Z (ρ : ℂ → ℂ) (k : ℕ) (L y : ℝ) := L * gap ρ k y / 2

variable {θ : ℝ}

lemma z_bound (ha : 0 < h X a) (hk : k ≠ 0) (ht : θ ∈ Ioc (0:ℝ) 1)
    {s : ℝ} (sp : 0 < s) :
    ∀ᶠ T in atTop, ∀ y ∈ spanY T θ,
      Z (mix X a) k (s * log T) y ≤ (s * log T)^2 := by
  obtain ⟨T₀,h⟩ := eventually_atTop.mp (cap ha k sp)
  filter_upwards [eventually_ge_atTop T₀, eventually_ge_atTop 3] with T hT big
  rintro y ⟨lo,hi⟩
  have lg : 1 < T := by linarith
  have yp : 0 < y := by linarith
  have up := log_twice big yp (by linarith [rpow_le_self_of_one_le lg.le ht.2])
  have g := (least ha hk y).2 (h y (hT.trans lo))
  have gp : gap (mix X a) k y ≤ 2 * (s * log T) := by
    rw [mul_left_comm]
    exact g.trans (mul_le_mul_of_nonneg_left up sp.le)
  rw [Z, mul_div_assoc, sq]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀' two_pos).mpr gp)
    (mul_nonneg sp.le (log_nonneg lg.le))

def factor (θ : ℝ) (n : ℕ) := θ / (20*n)

lemma z_tail (ha : 0 < h X a) (hk : k ≠ 0) (ht : θ ∈ Ioc (0:ℝ) 1)
    (n : ℕ) (hp : 0 < n) (he : Even n) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ T in atTop,
      let L := factor θ n * log T
      ∀ D ∈ Icc 1 L,
        (law T θ).real {y | D < Z (mix X a) k L y} ≤ K * D ^ (-(n/4 : ℝ)) := by
  obtain ⟨c,d,C,cp,hd,hC,h⟩ := loud_event X ht n hp he
  let H := max d (k/c)
  let q := (n/4 : ℝ)
  have hq : 0 < q := by unfold q; positivity
  refine ⟨max C (H^q), hC.le.trans (le_max_left ..), ?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with T ht tp
  rintro L D ⟨lo,hi⟩
  have dp := zero_lt_one.trans_le lo
  have lp := dp.trans_le hi
  rcases le_total D H with small|big
  · have := prob_ord T (rpow_pos_of_pos tp θ)
    refine measureReal_le_one.trans ?_
    rw [rpow_neg dp.le, ← div_eq_mul_inv]
    exact (one_le_div (by positivity)).mpr
      ((rpow_le_rpow dp.le small hq.le).trans (le_max_right ..))
  · obtain ⟨E,-,prob,loud⟩ := ht L (div_mul_eq_mul_div ..) D D
      (le_of_max_le_left big) le_rfl hi
    refine le_trans ?_ (prob.trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)))
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [ae_ord] with y hy
    intro high
    by_contra out
    have many := (loud y ⟨hy,out⟩).distinct _ ha
    have ge := ((div_le_iff₀' cp).mp (le_of_max_le_right big)).trans many
    have g := (least ha hk y).2 (via (box_ball ..) (Nat.cast_le.mp ge))
    apply (not_le_of_gt high)
    rw [Z, div_le_iff₀ two_pos]
    refine (mul_le_mul_of_nonneg_left g lp.le).trans ?_
    rw [mul_add, mul_div_cancel₀ _ lp.ne', mul_two]

end Distances

open Real Distances

theorem distances : Distances := by
  intro I _ X a ha k hk
  refine ⟨least ha hk, ?_⟩
  intro θ ht p hp
  obtain ⟨m,hm⟩ := exists_nat_gt (4*p)
  have pm : 0 < (m : ℝ) := lt_trans (by positivity) hm
  let n := 2*m
  have np : 0 < n := mul_pos (by decide) (by exact_mod_cast pm)
  have high : 2*p < n/4 := by unfold n; push_cast; linarith only [hm]
  obtain ⟨K,kp,tail⟩ := z_tail ha hk ht n np (even_two_mul _)
  let s := factor θ n
  have sp : 0 < s := div_pos ht.1 (by positivity)
  have large : Tendsto (fun T => s * log T) atTop atTop :=
    tendsto_log_atTop.const_mul_atTop sp
  refine ⟨(2/s)^p * (1+K+K),?_⟩
  filter_upwards [tail, z_bound ha hk ht sp, large.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 0] with T h bd hl tp
  intro f μ
  let z := Distances.Z (mix X a) k (s * log T)
  have : IsProbabilityMeasure μ := prob_ord T (rpow_pos_of_pos tp θ)
  have cg := continuous_gap ha hk
  have cz : Continuous z := (continuous_const.mul cg).div_const _
  have nn (y) : 0 ≤ z y := div_nonneg (mul_nonneg (zero_le_one.trans hl)
    (radius_nonneg hk (least ha hk y).1)) zero_le_two
  refine ⟨int_ord ((continuous_const.mul cg).rpow_const (fun _ => Or.inr hp.le)),?_⟩
  have eq : f = fun y => (2/s)^p * (z y)^p := by
    ext y
    rw [← mul_rpow (by positivity) (nn _)]
    unfold f z Distances.Z
    congr 1
    field_simp
  rw [eq, integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (moment_le cz.measurable nn hp high hl kp (ae_ord.mono bd) h)
    (by positivity)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Pixels
