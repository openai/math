module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Path.Phase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseTimeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Harness.APIHarness
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastDegreeAPIHigh

/-!
# Energy by commutation

Energy estimates for the atomic X norm, and an energy recovery
inequality with power floors in the spirit of ADS Xray.

We prove both by the commutator with time multipliers, avoiding
the need for pointwise computation of energy derivatives.

The first part develops time tests by differencing energy
averages, as well as tools on periodizing short intervals
for packet synthesis later.
The last part proves the dual test reduction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open RM
open RM.Period
open MeasureTheory Filter
open scoped Real Set Topology

/-! ## Support conditions on the line -/

namespace PathSupp

variable {c r R : ℝ}

section
variable {E : Type} [Zero E] {f : ℝ → E}

theorem mono (h : PathSupp c r f) (hle : r ≤ R) : PathSupp c R f :=
  fun t ht => (h t ht).trans hle

theorem eq_zero (h : PathSupp c r f) {t} (ht : r < |t - c|) : f t = 0 :=
  not_ne_iff.mp fun hne => ht.not_ge (h t hne)

theorem compact (h : PathSupp c r f) : HasCompactSupport f :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c r)
    (fun _ hx => h _ hx)

end

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}

theorem deriv (h : PathSupp c r f) : PathSupp c r (deriv f) := by
  intro t ht
  by_contra! hlt
  refine ht ?_
  have hzero : f =ᶠ[𝓝 t] fun _ => 0 := by
    have hc : ContinuousAt (fun s => |s - c|) t := by fun_prop
    filter_upwards [hc.eventually (lt_mem_nhds hlt)] with s hs
    exact h.eq_zero hs
  rw [hzero.deriv_eq, deriv_const]

end PathSupp

namespace Path

/-! ## Periodizing -/

section
variable [Period]

/-- Representative in the cell centered at c. -/
def near (c t : ℝ) : ℝ := c + fold (t - c)

def wrap (c : ℝ) {E : Type} (f : ℝ → E) (t : ℝ) : E := f (near c t)

theorem near_per (c : ℝ) : Function.Periodic (near c) len := fun t => by
  rw [near, near, add_sub_right_comm, fold_periodic]

theorem near_sum (c t : ℝ) : ∃ n : ℤ, near c t = t + n • len := by
  obtain ⟨n, hn⟩ := exists_fold (t - c)
  exact ⟨n, by rw [near, hn]; abel⟩

theorem per_near {E : Type} {f : ℝ → E} (hp : Function.Periodic f len) (c t : ℝ) :
    f (near c t) = f t := by
  obtain ⟨n, hn⟩ := near_sum c t
  rw [hn, hp.zsmul]

theorem abs_near (c t : ℝ) : |near c t - c| = arc t c := by rw [near, add_sub_cancel_left, arc]

theorem near_self {c t : ℝ} (h : |t - c| < len / 2) : near c t = t := by
  rw [near, fold_self h, add_sub_cancel]

theorem long : 6 < len := by
  rw [len]
  exact lt_of_lt_of_le (show 6 < 2 * π by linarith only [Real.pi_gt_three])
    (le_mul_of_one_le_right (by positivity) valid)

variable {E : Type} {f : ℝ → E} {c : ℝ}

theorem wrap_per (c : ℝ) (f : ℝ → E) : Function.Periodic (wrap c f) len :=
  (near_per c).comp f

theorem wrap_self [Zero E] (hs : PathSupp c 2 f) {t} (ht : |t - c| < len - 2) :
    wrap c f t = f t := by
  rcases lt_or_ge |t - c| (len / 2) with h | h
  · rw [wrap, near_self h]
  rw [hs.eq_zero (show 2 < |t - c| by linarith only [long, h])]
  apply hs.eq_zero
  obtain ⟨n, hn⟩ := near_sum c t
  rw [hn, add_sub_right_comm, zsmul_eq_mul]
  rcases eq_or_ne n 0 with rfl | hne
  · rw [Int.cast_zero, zero_mul, add_zero]; linarith only [long, h]
  rw [add_comm]
  apply lt_of_lt_of_le _ (abs_sub_abs_le_abs_add _ _)
  have hn1 : 1 ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
  have hn2 : len ≤ |(n : ℝ) * len| := by
    rw [abs_mul, abs_of_pos len_pos]
    exact le_mul_of_one_le_left len_pos.le hn1
  linarith only [hn2, ht]

theorem wrap_loc [Zero E] (hs : PathSupp c 2 f) (t) :
    wrap c f =ᶠ[𝓝 t] (fun s => f (s + (near c t - t))) := by
  have h : |t + (near c t - t) - c| < len - 2 := by
    rw [add_sub_cancel, abs_near]
    exact lt_of_le_of_lt (arc_bound ..) (by linarith only [long])
  obtain ⟨n, hn⟩ := near_sum c t
  rw [hn, add_sub_cancel_left] at h ⊢
  have hc : ContinuousAt (fun s => |s + n • len - c|) t := by fun_prop
  filter_upwards [hc.eventually (gt_mem_nhds h)] with s hs'
  exact ((wrap_per c f).zsmul n s).symm.trans (wrap_self hs hs')

theorem wrap_cont [Zero E] [TopologicalSpace E] (hs : PathSupp c 2 f) (hf : Continuous f) :
    Continuous (wrap c f) := by
  refine continuous_iff_continuousAt.mpr fun t => ContinuousAt.congr ?_ (wrap_loc hs t).symm
  fun_prop

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem wrap_cd (hs : PathSupp c 2 f) (hf : ContDiff ℝ 1 f) : ContDiff ℝ 1 (wrap c f) := by
  refine contDiff_iff_contDiffAt.mpr fun t => ContDiffAt.congr_of_eventuallyEq ?_ (wrap_loc hs t)
  fun_prop

theorem deriv_wrap (hs : PathSupp c 2 f) : deriv (wrap c f) = wrap c (deriv f) := by
  funext t
  rw [(wrap_loc hs t).deriv_eq, deriv_comp_add_const, add_sub_cancel, wrap]

def cell (c : ℝ) : Set ℝ := Set.Ioc (c - len / 2) (c - len / 2 + len)

theorem measurableSet_cell (c : ℝ) : MeasurableSet (cell c) := measurableSet_Ioc

theorem short_cell {c t : ℝ} (ht : |t - c| ≤ 2) : t ∈ cell c := by
  rw [abs_le] at ht
  constructor
  · linarith only [long, ht.1]
  · linarith only [long, ht.2]

omit [NormedSpace ℝ E] in
theorem wrap_cell (hs : PathSupp c 2 f) {t} (ht : t ∈ cell c) : wrap c f t = f t :=
  wrap_self hs (by rw [abs_lt]; constructor <;> linarith only [long, ht.1, ht.2])

variable [TimeAPI]

theorem integral_cell (hp : Function.Periodic f len) (hi : Integrable f timeVol) (c : ℝ) :
    ∫ t in cell c, f t = ∫ t, f t ∂timeVol := by
  rw [← time_integral hp hi (c - len / 2),
    intervalIntegral.integral_of_le (le_add_of_nonneg_right len_pos.le)]
  rfl

theorem integral_wrap (hs : PathSupp c 2 f) (hi : Integrable (wrap c f) timeVol) :
    ∫ t, wrap c f t ∂timeVol = ∫ t, f t := by
  rw [← integral_cell (wrap_per c f) hi c,
    setIntegral_congr_fun (measurableSet_cell c) (fun _ ht => wrap_cell hs ht)]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero
    fun _ ht => not_ne_iff.mp fun h => ht (short_cell (hs _ h))

end

open Tcook

section
variable [Period] {E : Type} [NormedAddCommGroup E] {f : ℝ → E}

theorem deriv_per [NormedSpace ℝ E] (hp : Function.Periodic f len) :
    Function.Periodic (deriv f) len := fun t => by
  rw [← deriv_comp_add_const, show (fun s => f (s + len)) = f from funext hp]

variable [TimeAPI]

theorem lp_wrap {c : ℝ} (hs : PathSupp c 2 f) (hf : Continuous f) :
    lpNorm (wrap c f) 2 timeVol = lpNorm f 2 volume := by
  rw [lp_two (wrap_cont hs hf).aestronglyMeasurable, lp_two hf.aestronglyMeasurable]
  refine congrArg Real.sqrt (integral_wrap (c := c) (f := fun t => ‖f t‖ ^ 2) ?_ ?_)
  · exact fun t h => hs t (fun hz => h (by simp [hz]))
  · exact lp_sq_int (memLp_timeVol (wrap_cont hs hf))

/-! ## Supremum of scalar time multipliers -/

private theorem by_average {g : ℝ → ℝ} (hp : Function.Periodic g len)
    (hc : Continuous g) (hn : ∀ t, 0 ≤ g t) (t : ℝ) {A : ℝ}
    (h : ∀ s ∈ Set.Ioc t (t + len), A ≤ g s) : A ≤ ∫ s, g s ∂timeVol := by
  rcases le_total A 0 with hA | hA
  · exact hA.trans (integral_nonneg hn)
  rw [← time_integral hp ((memLp_timeVol hc).integrable le_rfl) t,
    intervalIntegral.integral_of_le (le_add_of_nonneg_right len_pos.le)]
  refine le_trans ?_ (setIntegral_mono_on continuous_const.integrableOn_Ioc hc.integrableOn_Ioc
    measurableSet_Ioc h)

  rw [setIntegral_const, Real.volume_real_Ioc_of_le (le_add_of_nonneg_right len_pos.le),
    add_sub_cancel_left, smul_eq_mul]
  exact le_mul_of_one_le_left hA (by linarith only [long])

private theorem by_deriv [NormedSpace ℝ E] [CompleteSpace E] (hp : Function.Periodic f len)
    (hc : ContDiff ℝ 1 f) (t : ℝ) :
    ‖f t‖ ≤ (∫ s, ‖f s‖ ∂timeVol) + ∫ s, ‖deriv f s‖ ∂timeVol := by
  rw [← sub_le_iff_le_add]
  apply by_average (hp.comp _) hc.continuous.norm (fun _ => norm_nonneg _) t
  intro s hs
  rw [sub_le_comm]
  refine (norm_sub_norm_le _ _).trans ?_
  have cd := hc.continuous_deriv le_rfl
  rw [norm_sub_rev, ← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => (hc.differentiable one_ne_zero x).hasDerivAt) (cd.intervalIntegrable _ _),
    intervalIntegral.integral_of_le hs.1.le,
    ← time_integral (f := fun s => ‖deriv f s‖) ((deriv_per hp).comp (‖·‖))
      ((memLp_timeVol cd.norm).integrable le_rfl) t,
    intervalIntegral.integral_of_le (le_add_of_nonneg_right len_pos.le)]
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_mono_set cd.norm.integrableOn_Ioc (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall (Set.Ioc_subset_Ioc_right hs.2)))

omit [Period] [TimeAPI] in
private theorem deriv_sqrt {x a b m : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 1 ≤ m)
    (h : x ^ 2 ≤ a ^ 2 + 2 * (a * b)) : x ≤ 2 * √(a * (m * a + b)) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  linarith only [h, mul_nonneg ha hb, le_mul_of_one_le_left (sq_nonneg a) hm, sq_nonneg a]

theorem time_eval (R : ℝ) {a : ℝ → ℂ} (hp : Function.Periodic a len)
    (ha : ContDiff ℝ 1 a) (t : ℝ) : ‖a t‖ ≤ 2 * timeCost R a := by
  refine deriv_sqrt lpNorm_nonneg lpNorm_nonneg (one_le_pathMass R) ?_
  have d (s) : ‖deriv (a * a) s‖ = 2 * (‖a s‖ * ‖deriv a s‖) := by
    have hs := ha.differentiable one_ne_zero s
    rw [deriv_mul hs hs, mul_comm (deriv a s), ← two_mul, norm_mul, norm_mul]
    norm_num
  have h := by_deriv (hp.mul hp) (ha.mul ha) t
  simp only [d, Pi.mul_apply, norm_mul, integral_const_mul] at h
  simp only [← sq] at h
  rw [lp_two_sq ha.continuous.aestronglyMeasurable]
  refine h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (lp_cs ?_ ?_) (by norm_num)))
  · exact memLp_timeVol ha.continuous
  · exact memLp_timeVol (ha.continuous_deriv le_rfl)

end

/-! ## Smooth time steps -/

section

def cap (c r t : ℝ) : ℝ :=
  min 1 (max 0 (2 - 2 * |t - c| / r))

theorem cap_cont (c r : ℝ) : Continuous (cap c r) := by unfold cap; fun_prop

theorem cap_range (c r t : ℝ) : cap c r t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left ..), min_le_left ..⟩

variable (c : ℝ) {r : ℝ}

theorem cap_one (hr : 0 < r) {t : ℝ} (ht : |t - c| ≤ r / 2) : cap c r t = 1 := by
  have h : 2 * |t - c| / r ≤ 1 := (div_le_one hr).mpr (by linarith only [ht])
  exact min_eq_left (le_sup_of_le_right (by linarith only [h]))

theorem cap_supp (hr : 0 < r) : PathSupp c r (cap c r) := by
  intro t ht
  by_contra! hx
  have h : 2 ≤ 2 * |t - c| / r := (le_div_iff₀ hr).mpr (by linarith only [hx])
  exact ht (by rw [cap, max_eq_left (sub_nonpos.mpr h), min_eq_right zero_le_one])

theorem cap_mass (hr : 0 < r) : r ≤ ∫ t, cap c r t := by
  calc
    _ = ∫ _ in Set.Icc (c - r/2) (c + r/2), (1 : ℝ) := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith only [hr]), smul_eq_mul]
      ring
    _ = ∫ t in Set.Icc (c - r/2) (c + r/2), cap c r t := by

      refine setIntegral_congr_fun measurableSet_Icc fun _ ht => (cap_one c hr ?_).symm
      rw [abs_le]; constructor <;> linarith only [ht.1, ht.2]
    _ ≤ _ := setIntegral_le_integral
      ((cap_cont ..).integrable_of_hasCompactSupport (cap_supp c hr).compact)
      (Eventually.of_forall fun t => (cap_range c r t).1)

/-- A mass-one approximant at time c and radius r. -/
def tip (c r t : ℝ) : ℝ :=
  cap c r t / ∫ s, cap c r s

theorem tip_cont (c r : ℝ) : Continuous (tip c r) := (cap_cont ..).div_const _

theorem tip_nonneg (hr : 0 < r) (t) : 0 ≤ tip c r t :=
  div_nonneg (cap_range ..).1 (hr.le.trans (cap_mass c hr))

theorem tip_le (hr : 0 < r) (t) : tip c r t ≤ 1 / r :=
  div_le_div₀ zero_le_one (cap_range ..).2 hr (cap_mass c hr)

theorem tip_supp (hr : 0 < r) : PathSupp c r (tip c r) :=
  fun t ht => cap_supp c hr t fun h => ht (by rw [tip, h, zero_div])

theorem tip_int (hr : 0 < r) : Integrable (tip c r) :=
  (tip_cont ..).integrable_of_hasCompactSupport (tip_supp c hr).compact

theorem tip_mass (hr : 0 < r) : ∫ t, tip c r t = 1 := by
  unfold tip
  rw [integral_div, div_self (hr.trans_le (cap_mass c hr)).ne']

attribute [irreducible] tip

def ramp (c r t : ℝ) : ℝ := ∫ s in Set.Iic t, tip c r s

theorem ramp_range (hr : 0 < r) (t) : ramp c r t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨integral_nonneg (tip_nonneg c hr), (setIntegral_le_integral (tip_int c hr)
    (Eventually.of_forall (tip_nonneg c hr))).trans (tip_mass c hr).le⟩

theorem ramp_zero (hr : 0 < r) {t} (ht : t < c - r) : ramp c r t = 0 := by
  rw [ramp, setIntegral_congr_fun measurableSet_Iic (g := fun _ => 0), integral_zero]
  exact fun s (hs : s ≤ t) =>
    (tip_supp c hr).eq_zero (lt_of_lt_of_le (by linarith only [hs, ht]) (neg_le_abs _))

theorem ramp_one (hr : 0 < r) {t} (ht : c + r ≤ t) : ramp c r t = 1 := by
  rw [ramp, setIntegral_eq_integral_of_forall_compl_eq_zero, tip_mass c hr]
  exact fun s (hs : ¬s ≤ t) =>
    (tip_supp c hr).eq_zero (lt_of_lt_of_le (by linarith only [hs, ht]) (le_abs_self _))

private theorem ramp_eq (hr : 0 < r) : ramp c r =
    fun t => ∫ s in (c - 2*r)..t, tip c r s := by
  funext t
  rw [← intervalIntegral.integral_Iic_sub_Iic
    (tip_int c hr).integrableOn (tip_int c hr).integrableOn]
  change _ = ramp c r t - ramp c r _
  rw [ramp_zero c hr (show c - 2*r < _ by linarith only [hr]), sub_zero]

theorem ramp_cd (hr : 0 < r) : ContDiff ℝ 1 (ramp c r) := by
  rw [ramp_eq c hr]
  exact primitive_contDiff (tip_cont ..) _

theorem ramp_deriv (hr : 0 < r) : deriv (ramp c r) = tip c r := by
  rw [ramp_eq c hr]
  exact primitive_deriv (tip_cont ..) _

attribute [irreducible] ramp

/-- Primitive of a fine bump minus a coarse bump. -/
def band (c s r : ℝ) : ℝ → ℝ := ramp c s - ramp c r

variable {s : ℝ} (hs : 0 < s)
include hs

theorem band_cd (hr : 0 < r) : ContDiff ℝ 1 (band c s r) :=
  (ramp_cd c hs).sub (ramp_cd c hr)

theorem band_deriv (hr : 0 < r) : deriv (band c s r) = tip c s - tip c r := by
  funext t
  rw [band, deriv_sub ((ramp_cd c hs).differentiable one_ne_zero t)
    ((ramp_cd c hr).differentiable one_ne_zero t), ramp_deriv c hs, ramp_deriv c hr]
  rfl

theorem band_le (hr : 0 < r) (t) : |band c s r t| ≤ 1 := by
  obtain ⟨h₁, h₂⟩ := ramp_range c hs t
  obtain ⟨h₃, h₄⟩ := ramp_range c hr t
  rw [band, Pi.sub_apply, abs_sub_le_iff]
  exact ⟨(sub_le_self _ h₃).trans h₂, (sub_le_self _ h₁).trans h₄⟩

theorem band_deriv_le (hle : s ≤ r) (t) : |deriv (band c s r) t| ≤ 1 / s := by
  have hr := hs.trans_le hle
  rw [band_deriv c hs hr, Pi.sub_apply, abs_sub_le_iff]
  constructor
  · exact (sub_le_self _ (tip_nonneg c hr _)).trans (tip_le c hs _)
  · exact (sub_le_self _ (tip_nonneg c hs _)).trans ((tip_le c hr _).trans
      (one_div_le_one_div_of_le hs hle))

theorem band_supp (hle : s ≤ r) : PathSupp c r (band c s r) := by
  have hr := hs.trans_le hle
  intro t ht
  rw [abs_le]
  constructor
  · by_contra! h
    exact ht (by rw [band, Pi.sub_apply, ramp_zero c hs (by linarith only [h, hle]),
      ramp_zero c hr (by linarith only [h]), sub_self])
  · by_contra! h
    exact ht (by rw [band, Pi.sub_apply, ramp_one c hs (by linarith only [h, hle]),
      ramp_one c hr (by linarith only [h]), sub_self])

end

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : ℝ → E} {c r R C : ℝ}

theorem bump_atom (hr : r ∈ Set.Ioc 0 1) (hle : r ≤ R) (hs : PathSupp c r a)
    (ha : ∀ t, ‖a t‖ ≤ C) (hd : ∀ t, ‖deriv a t‖ ≤ C / r) :
    Tatom R a ≤ 2 * C := by
  obtain ⟨hr0, hr1⟩ := hr
  have hc := (norm_nonneg _).trans (ha 0)
  have hm : pathMass R ≤ r⁻¹ := max_le ((one_le_inv₀ hr0).mpr hr1) (inv_anti₀ hr0 hle)
  rw [Tatom, Tgraph, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ (C * √(2*r)) * (r⁻¹ * (C * √(2*r)) + C / r * √(2*r)) := by
      have hp := pathMass_nonneg R
      have hn : 0 ≤ lpNorm a 2 volume := lpNorm_nonneg
      have hn' : 0 ≤ lpNorm (deriv a) 2 volume := lpNorm_nonneg
      have h₁ := lp_supp hs hr0.le ha
      have h₂ := lp_supp hs.deriv hr0.le hd
      gcongr
    _ = _ := by
      field_simp
      rw [Real.sq_sqrt (by positivity)]
      ring

end

section

variable [Period] [TimeAPI]

theorem timeCost_wrap (R : ℝ) {c : ℝ} {f : ℝ → ℂ}
    (hs : PathSupp c 2 f) (hf : ContDiff ℝ 1 f) : timeCost R (wrap c f) = Tatom R f := by
  rw [timeCost, Tatom, Tgraph, deriv_wrap hs, lp_wrap hs hf.continuous,
    lp_wrap hs.deriv (hf.continuous_deriv le_rfl)]

theorem timeCost_band (c : ℝ) {r : ℝ} (hr : r ∈ Set.Ioc 0 1) :
    timeCost 1 (fun t => (wrap c (band c (r/2) r) t : ℝ)) ≤ 4 := by
  let f (t : ℝ) : ℂ := band c (r/2) r t
  have hs := half_pos hr.1
  have hb : PathSupp c r f :=
    fun t h => band_supp c hs (half_le_self hr.1.le) t (fun e => h (by simp [f, e]))
  have hcd := band_cd c hs hr.1
  change timeCost 1 (wrap c f) ≤ _
  rw [timeCost_wrap _ (hb.mono (hr.2.trans one_le_two)) (Complex.ofRealCLM.contDiff.comp hcd),
    show (4 : ℝ) = 2 * 2 by norm_num]
  apply bump_atom hr hr.2 hb
  · exact fun t => (Complex.norm_real _).le.trans ((band_le c hs hr.1 t).trans one_le_two)
  · intro t
    rw [show deriv f t = _ from ((hcd.differentiable one_ne_zero t).hasDerivAt.ofReal_comp).deriv,
      Complex.norm_real, ← show 1 / (r/2) = 2 / r by rw [one_div_div]]
    exact band_deriv_le c hs (half_le_self hr.1.le) t

end

/-! ## Testing a periodic energy -/

section

variable [Period]

/-- A continuous energy density with Hölder modulus. -/
structure Reading (e : ℝ → ℝ) (K : ℝ) : Prop where
  nonneg (t) : 0 ≤ e t
  cont : Continuous e
  per : Function.Periodic e len
  cost : 0 ≤ K
  modulus (t s) : e t - e s ≤ K * √|s - t|

namespace Reading

/-- Tip average. -/
def avg (e : ℝ → ℝ) (c r : ℝ) : ℝ :=
  ∫ t, tip c r t * e t

variable {e : ℝ → ℝ} {K : ℝ} (h : Reading e K)
include h

theorem integrable (c) {r} (hr : 0 < r) : Integrable (fun t => tip c r t * e t) :=
  ((tip_cont ..).mul h.cont).integrable_of_hasCompactSupport (tip_supp c hr).compact.mul_right

theorem err (c) {r} (hr : 0 < r) : e c ≤ avg e c r + K * √r := by
  rw [← sub_le_iff_le_add]
  calc
    _ = ∫ t, tip c r t * (e c - K * √r) := by rw [integral_mul_const, tip_mass c hr, one_mul]
    _ ≤ _ := by
      apply integral_mono ((tip_int c hr).mul_const _) (h.integrable c hr)
      intro t
      dsimp only
      by_cases ht : tip c r t = 0
      · rw [ht, zero_mul, zero_mul]
      apply mul_le_mul_of_nonneg_left _ (tip_nonneg c hr t)
      rw [sub_le_comm]
      exact (h.modulus c t).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (tip_supp c hr t ht)) h.cost)

variable [TimeAPI]

theorem wrapTest {c : ℝ} {a : ℝ → ℝ} (hs : PathSupp c 2 a) (ha : Continuous a) :
    (∫ t, wrap c a t * e t ∂timeVol) = ∫ t, a t * e t := by
  have hs' : PathSupp c 2 (a * e) := fun t ht => hs t (left_ne_zero_of_mul ht)
  have he : wrap c (a * e) = fun t => wrap c a t * e t := by
    funext t
    rw [wrap, Pi.mul_apply, per_near h.per]
    rfl
  rw [← he, integral_wrap hs'
    ((memLp_timeVol (wrap_cont hs' (ha.mul h.cont))).integrable le_rfl)]
  rfl

theorem coarse (c) : avg e c 1 ≤ ∫ t, e t ∂timeVol := by
  have hs := (tip_supp c zero_lt_one).mono one_le_two
  rw [avg, ← h.wrapTest hs (tip_cont ..)]
  apply integral_mono ((memLp_timeVol ((wrap_cont hs (tip_cont ..)).mul h.cont)).integrable le_rfl)
    ((memLp_timeVol h.cont).integrable le_rfl)
  exact fun t => mul_le_of_le_one_left (h.nonneg _) ((tip_le c zero_lt_one _).trans (by norm_num))

theorem bandTest (c : ℝ) {s r : ℝ} (hs : 0 < s) (hle : s ≤ r) (hr : r ≤ 1) :
    (∫ t, deriv (wrap c (band c s r)) t * e t ∂timeVol) = avg e c s - avg e c r := by
  have hp := hs.trans_le hle
  have hsu := (band_supp c hs hle).mono (hr.trans one_le_two)
  rw [deriv_wrap hsu, h.wrapTest hsu.deriv ((band_cd c hs hp).continuous_deriv le_rfl),
    band_deriv c hs hp, avg, avg, ← integral_sub (h.integrable c hs) (h.integrable c hp)]
  simp only [Pi.sub_apply, sub_mul]

/-- Bounding energy by testing against bounded multipliers. -/
theorem by_bounded {B : ℝ}
    (test : ∀ a : ℝ → ℝ, Function.Periodic a len → ContDiff ℝ 1 a → (∀ t, |a t| ≤ 1) →
      (∫ t, deriv a t * e t ∂timeVol) ≤ B)
    (c) : e c ≤ (∫ t, e t ∂timeVol) + B := by
  have hi (s : ℝ) (hs : 0 < s) (hle : s ≤ 1) :
      e c ≤ (∫ t, e t ∂timeVol) + B + K * √s := by
    refine (h.err c hs).trans (add_le_add ?_ le_rfl)
    refine le_trans ?_ (add_le_add (h.coarse c) le_rfl)
    rw [← sub_le_iff_le_add', ← h.bandTest c hs hle le_rfl]
    exact test _ (wrap_per _ _) (wrap_cd ((band_supp c hs hle).mono one_le_two)
      (band_cd c hs zero_lt_one)) (fun _ => band_le c hs zero_lt_one _)
  have hc : Continuous (fun s => (∫ t, e t ∂timeVol) + B + K * √s) := by fun_prop
  have hb := hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)
  have he := ge_of_tendsto hb (b := e c) (by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
    exact hi s hs.1 hs.2)
  simpa using he

/-- Bounding energy by testing against multipliers of bounded time cost. -/
theorem by_cost {B : ℝ}
    (test : ∀ a : ℝ → ℝ, Function.Periodic a len → ContDiff ℝ 1 a →
      timeCost 1 (fun t => a t) ≤ 4 → (∫ t, deriv a t * e t ∂timeVol) ≤ B)
    (n : ℕ) (c) :
    e c ≤ (∫ t, e t ∂timeVol) + n * B + √(1 / 2 ^ n) * K := by
  rw [mul_comm _ K]
  refine (h.err c (by positivity)).trans (add_le_add ?_ le_rfl)
  induction n with
  | zero => simp [h.coarse c]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, pow_succ, ← div_div]
    refine le_trans ?_ (add_le_add ih le_rfl)
    let r : ℝ := 1 / 2 ^ n
    have hp : 0 < r := by dsimp [r]; positivity
    have hr : r ≤ 1 := div_le_self zero_le_one (one_le_pow₀ one_le_two)
    have hs := half_pos hp
    have hle := (half_lt_self hp).le
    rw [← sub_le_iff_le_add', ← h.bandTest c hs hle hr]
    exact test _ (wrap_per _ _) (wrap_cd ((band_supp c hs hle).mono (hr.trans one_le_two))
      (band_cd c hs hp)) (timeCost_band c ⟨hp, hr⟩)

end Reading
end

/-! ## Reading wave energy -/

open Micro

section
variable [Period]

def edge (x : Wave) (t : ℝ) : ℝ := wnorm 1 (atTime x t)

def crest (x : Wave) : ℝ := ⨆ t, edge x t

def charge (x : Wave) (t : ℝ) : ℝ := edge x t ^ 2

theorem edge_nonneg (x t) : 0 ≤ edge x t := wnorm_nonneg ..

theorem edge_per (x) : Function.Periodic (edge x) len :=
  (atTime_per x).comp _

theorem edge_eq (x t) : edge x t = wnorm 1 (atTime x t) := rfl

attribute [irreducible] edge

variable [TimeAPI] {x : Wave}

theorem slice_fits (hx : Fits (full 1) x) (t) : Fits 1 (atTime x t) :=
  fits_atTime_one (hx.wmono (temp_le_full zero_le_one)) t

theorem edge_cont (hx : Fits (full 1) x) : Continuous (edge x) := by
  unfold edge
  exact continuous_wnorm_atTime_one (hx.wmono (temp_le_full zero_le_one))

theorem edge_full (hx : Fits (full 1) x) (t) : edge x t ≤ 4 * wnorm (full 1) x := by
  rw [edge_eq]
  exact (ball_atTime_one (hx.self.wmono (temp_le_full zero_le_one)) _).wnorm_le

theorem edge_crest (hx : Fits (full 1) x) (t) : edge x t ≤ crest x :=
  le_ciSup ⟨_, Set.forall_mem_range.mpr (edge_full hx)⟩ t

theorem crest_ball (hx : Fits (full 1) x) (t) : Ball 1 (atTime x t) (crest x) :=
  (slice_fits hx t).self.mono (by rw [← edge_eq]; exact edge_crest hx t)

omit [TimeAPI] in
theorem crest_le {B : ℝ} (h : ∀ t, edge x t ≤ B) : crest x ≤ B := ciSup_le h

theorem crest_nonneg (hx : Fits (full 1) x) : 0 ≤ crest x :=
  (edge_nonneg ..).trans (edge_crest hx 0)

omit [TimeAPI] in
theorem crest_sq_le {B : ℝ} (hc : 0 ≤ crest x) (h : ∀ t, charge x t ≤ B) : crest x ^ 2 ≤ B := by
  rw [← Real.le_sqrt hc ((sq_nonneg _).trans (h 0))]
  exact crest_le fun t => Real.le_sqrt_of_sq_le (h t)

theorem charge_reading (hx : Fits (full 1) x) :
    Reading (charge x) (64 * wnorm (full 1) x ^ 2) where
  nonneg _ := sq_nonneg _
  cont := (edge_cont hx).pow _
  per := (edge_per x).comp (·^2)
  cost := by positivity
  modulus t s := by
    have hm : edge x t - edge x s ≤ 8 * √|s - t| * wnorm (full 1) x := by
      have b := (ball_atTime_sub_one (hx.self.wmono (temp_le_full zero_le_one)) t s).add
        (slice_fits hx s).self
      rw [sub_add_cancel] at b
      rw [edge_eq, edge_eq, sub_le_iff_le_add, abs_sub_comm]
      exact b.wnorm_le
    rw [charge, charge, sq_sub_sq, mul_comm]
    refine (mul_le_mul hm (add_le_add (edge_full hx t) (edge_full hx s))
      (add_nonneg (edge_nonneg ..) (edge_nonneg ..))
      (mul_nonneg (by positivity) (wnorm_nonneg ..))).trans ?_
    exact le_of_eq (by ring)

theorem charge_mass (hx : Fits 1 x) : ∫ t, charge x t ∂timeVol = wnorm 1 x ^ 2 := by
  rw [wnorm_sq_eq_atTime_one hx]
  simp only [charge, edge_eq]

theorem edge_mem (hx : Fits 1 x) : MemLp (edge x) 2 timeVol := by
  have hi : Integrable (fun t => edge x t ^ 2) timeVol := by
    simp only [edge_eq]
    exact (tl2_atTime_one hx).integrable
  have hm : AEStronglyMeasurable (edge x) timeVol := by
    refine (Real.continuous_sqrt.comp_aestronglyMeasurable hi.1).congr ?_
    exact Eventually.of_forall fun _ => Real.sqrt_sq (edge_nonneg ..)
  apply (integrable_norm_rpow_iff hm (by norm_num) (by norm_num)).mp
  simpa using hi

theorem edge_lp (hx : Fits 1 x) : lpNorm (edge x) 2 timeVol = wnorm 1 x := by
  rw [lp_two (edge_mem hx).aestronglyMeasurable]
  have h : (fun t => ‖edge x t‖ ^ 2) = charge x := by
    funext t
    rw [Real.norm_of_nonneg (edge_nonneg ..)]
    rfl
  rw [h, charge_mass hx, Real.sqrt_sq (wnorm_nonneg ..)]

end

section

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {f : ℝ → E} {g : ℝ → F} {μ ν : Measure ℝ}

theorem lp_mono_ae (hg : MemLp g 2 μ) (h : ∀ᵐ t ∂μ, ‖f t‖ ≤ ‖g t‖) :
    lpNorm f 2 μ ≤ lpNorm g 2 μ := by
  by_cases hf : AEStronglyMeasurable f μ
  · rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    exact ENNReal.toReal_mono hg.eLpNorm_lt_top.ne (eLpNorm_mono_ae hf h)
  · rw [lpNorm_of_not_aestronglyMeasurable hf]
    exact lpNorm_nonneg

theorem lp_mono_ae_mul (hg : MemLp g 2 μ) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ᵐ t ∂μ, ‖f t‖ ≤ C * ‖g t‖) : lpNorm f 2 μ ≤ C * lpNorm g 2 μ := by
  apply le_trans (lp_mono_ae (hg.norm.const_smul C)
    (h.mono fun _ ht => ht.trans (le_abs_self _)))
  change lpNorm (C • _) _ _ ≤ _
  rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hc, lpNorm_norm hg.aestronglyMeasurable]

theorem lp_restrict (hf : MemLp f 2 ν) (h : μ ≤ ν) :
    lpNorm f 2 μ ≤ lpNorm f 2 ν := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hf.eLpNorm_lt_top.ne (eLpNorm_mono_measure _ h)

variable [Period] [TimeAPI]

theorem mem_cell (hp : Function.Periodic f len) (hf : MemLp f 2 timeVol) (c) :
    MemLp f 2 (volume.restrict (cell c)) :=
  (time_memLp hp hf _ _).mono_measure (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)

theorem lp_cell (hp : Function.Periodic f len) (hf : MemLp f 2 timeVol) (c) :
    lpNorm f 2 (volume.restrict (cell c)) = lpNorm f 2 timeVol := by
  rw [lp_two (mem_cell hp hf c).aestronglyMeasurable, lp_two hf.aestronglyMeasurable, integral_cell _ (lp_sq_int hf)]
  exact hp.comp (fun x => ‖x‖ ^ 2)

theorem edge_cell {x : Wave} (hx : Fits 1 x) (c) : MemLp (edge x) 2 (volume.restrict (cell c)) :=
  mem_cell (edge_per _) (edge_mem hx) _

theorem edge_lp_cell {x : Wave} (hx : Fits 1 x) (c) :
    lpNorm (edge x) 2 (volume.restrict (cell c)) = wnorm 1 x :=
  (lp_cell (edge_per _) (edge_mem hx) _).trans (edge_lp hx)

end

/-! ## Multiplication by a function of time -/

abbrev Drum := COp WaveIx WaveIx

section

variable [Period]

theorem floor1 {x : Wave} (hx : Fits (full 1) x) : Fits 1 x :=
  hx.wmono (full.one_le zero_le_one)

def toll (a : ℝ → ℂ) : Drum :=
  scalarOp (fun z => a z.1)

theorem toll_def (a : ℝ → ℂ) : toll a = scalarOp (fun z => a z.1) := rfl

attribute [irreducible] toll

theorem toll_real (a : ℝ → ℝ) : (toll (fun t => a t))† = toll (fun t => a t) := by
  rw [toll_def, dag_scalarOp]
  simp only [Complex.conj_ofReal]

variable {a : ℝ → ℂ}

section
variable [BaseAPI]

theorem toll_mmaps (ha : Continuous a) : MMaps 1 1 (toll a) := by
  rw [toll_def]
  exact mmaps_scalarOp (memLp_cylVol (ha.comp continuous_fst))

theorem toll_full (hp : Function.Periodic a len) (ha : ContDiff ℝ 1 a) :
    MMaps (full 1) (full 1) (toll a) := by
  rw [toll_def]
  refine mmaps_scalarOp_full (n := 1) (fun z => hp _) ?_ (by norm_num)
  rw [Nat.cast_one]
  exact fun _ => ⟨fun _ _ => (ha.comp (show ContDiff ℝ 1 (fun v : V 4 => v 0)
    by fun_prop)).contDiffAt.contDiffWithinAt⟩

theorem toll_mbd (ha : Continuous a) {C} (h : ∀ t, ‖a t‖ ≤ C) :
    MBd 1 1 (toll a) C := by
  rw [toll_def]
  exact mbd_scalarOp (ha.comp continuous_fst).aestronglyMeasurable
    (Eventually.of_forall fun _ => h _)

theorem toll_frame (hp : Function.Periodic a len) (ha : ContDiff ℝ 1 a) :
    frameOp 0 ⊚ toll a - toll a ⊚ frameOp 0 = toll (deriv a) := by
  rw [toll_def, toll_def]
  exact comm_frameOp_zero_scalarOp (fun _ => hp _)
    ((memLp_cylVol (ha.continuous.comp continuous_fst)).integrable le_rfl)
    ((memLp_cylVol ((ha.continuous_deriv le_rfl).comp continuous_fst)).integrable le_rfl)
    (Eventually.of_forall fun _ t => (ha.differentiable one_ne_zero t).hasDerivAt)

end

variable [TimeAPI] {x : Wave}

theorem toll_slice (hp : Function.Periodic a len) (ha : Continuous a)
    (hx : Fits (full 1) x) (t) :
    atTime (toll a x) t = a t • atTime x t := by
  have hs := sliceable_of_one (floor1 hx)
  have hc := continuous_atTime_one (hx.wmono (temp_le_full zero_le_one))
  nth_rw 1 [← byTime_atTime hs]
  rw [toll_def, scalarOp_time_byTime hp ha (each_atTime hs), atTime_byTime]
  · exact fun t => by rw [hp t, atTime_per]
  · exact ha.smul hc

variable [BaseAPI]

theorem toll_norm (hp : Function.Periodic a len) (ha : Continuous a)
    (hx : Fits (full 1) x) :
    wnorm 1 (toll a x) ≤ lpNorm a 2 timeVol * crest x := by
  rw [← edge_lp ((toll_mmaps ha).ap (floor1 hx)), mul_comm]
  refine lp_mono_mul (crest_nonneg hx) (memLp_timeVol ha) ?_
  intro t
  rw [Real.norm_of_nonneg (edge_nonneg ..), edge_eq, toll_slice hp ha hx, mul_comm]
  exact ((crest_ball hx t).smul _).wnorm_le

theorem toll_pair {a : ℝ → ℝ} (hp : Function.Periodic a len) (ha : Continuous a)
    (hx : Fits (full 1) x) :
    pair x (toll (fun t => a t) x) = ↑(∫ t, a t * charge x t ∂timeVol) := by
  have hc : Continuous (fun t => (a t : ℂ)) := by fun_prop
  have hp' : Function.Periodic (fun t => (a t : ℂ)) len := hp.comp Complex.ofReal
  rw [pair_eq_atTime_one (floor1 hx) ((toll_mmaps hc).ap (floor1 hx)),
    ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [toll_slice hp' hc hx, pair_smul_right,
    (slice_fits hx t).pair_self, Complex.ofReal_mul, charge, edge_eq]

end

end Path
end

section
namespace Path
open scoped Ultra.Auction

open RM Action Micro Ultra
open RM.Period MeasureTheory
open scoped Real ComplexConjugate

/-! ## Signed clocks -/

/-- i times sense. -/
def pend : Drum := MatOp.diag fun p => Complex.I * p.2.1.val

def spend : SOp WaveIx WaveIx := MatOp.diag fun p => Complex.I * p.2.1.val

section
variable [Period]

/-- A clock: signed self-adjoint with a time-commutator law. -/
structure Clock (D : Drum) : Prop where
  maps : MMaps (full 1) 1 D
  dag : D† = D
  pend_comm : pend ⊚ D = D ⊚ pend
  law {a : ℝ → ℂ} (hp : Function.Periodic a len) (ha : ContDiff ℝ 1 a) :
    D ⊚ toll a - toll a ⊚ D = pend ⊚ toll (deriv a)

end

theorem pend_mbd (w) : MBd w w pend 1 := by
  refine MBd.diag zero_le_one fun i => ?_
  simp

theorem pend_maps (w) : MMaps w w pend := (pend_mbd w).maps

theorem pend_norm {w} {x : Wave} (hx : Fits w x) : wnorm w (pend x) ≤ wnorm w x :=
  ((pend_mbd w).ap hx.self).wnorm_le.trans (one_mul _).le

theorem pend_comm {T : Drum}
    (h : ∀ q p, T.get q p ≠ 0 → q.2.1 = p.2.1) : pend ⊚ T = T ⊚ pend := by
  ext q p
  rw [pend, MatOp.diag_mul_get, MatOp.mul_diag_get]
  by_cases he : T.get q p = 0
  · rw [he, mul_zero, zero_mul]
  · rw [h q p he, mul_comm]

theorem pend_local [Period] [TimeAPI] : LocalTime pend (fun _ => spend) := by
  have h : fiberOp (fun _ => spend) = pend := by rw [spend, fiberOp_diag]; rfl
  rw [← h]
  exact LocalTime.const (.diag _) (.diag _)

theorem pend_toll [Period] [TimeAPI] {a : ℝ → ℂ}
    (hp : Function.Periodic a len) (ha : Continuous a) :
    pend ⊚ toll a = toll a ⊚ pend := by rw [toll_def]; exact pend_local.comm_scalar hp ha

theorem pend_pair (x y : Wave) : pair (pend x) (pend y) = pair x y := by
  unfold pair pend
  refine congrArg hsum (funext fun i => ?_)
  rw [MatOp.diag_ap, MatOp.diag_ap, map_mul, mul_mul_mul_comm, Complex.conj_mul']
  simp

theorem pend_pair_skew (x y : Wave) : pair (pend x) y = -pair x (pend y) := by
  rw [← pair_neg_right]
  unfold pair pend
  refine congrArg hsum (funext fun i => ?_)
  rw [MatOp.diag_ap, map_mul, map_mul, Pi.neg_apply, MatOp.diag_ap,
    Complex.conj_I, Complex.conj_ofReal]
  ring

section
variable [Period] [JointAPI]

theorem senseTau_diag :
    senseTau = MatOp.diag (fun p => (p.2.1.val : ℂ) * tau p.1.1) := by
  rw [senseTau, csp_eq]
  exact JointAPI.cjoint_right (fun s k _ => s.val * tau k)

theorem senseTau_pend : senseTau = pend ⊚ frameOp 0 := by
  rw [senseTau_diag, pend, frameOp_zero, MatOp.diag_mul_diag]
  refine congrArg MatOp.diag (funext fun i => ?_)
  rw [Pi.mul_apply]
  linear_combination ((i.2.1.val : ℂ) * tau i.1.1) * Complex.I_sq

theorem senseTau_dag : senseTau† = senseTau := by
  rw [senseTau_diag, MatOp.dag_diag]
  refine congrArg MatOp.diag (funext fun i => ?_)
  simp

theorem senseTau_comm : pend ⊚ senseTau = senseTau ⊚ pend := by
  rw [pend, senseTau_diag, MatOp.diag_mul_diag, MatOp.diag_mul_diag, mul_comm]

variable [TimeAPI] [BaseAPI]

theorem senseTau_law {a : ℝ → ℂ} (hp : Function.Periodic a len) (ha : ContDiff ℝ 1 a) :
    senseTau ⊚ toll a - toll a ⊚ senseTau = pend ⊚ toll (deriv a) := by
  have hf : pend.RowFin := .diag _
  rw [← toll_frame hp ha, senseTau_pend, MatOp.mul_sub, hf.mul_assoc,
    ← hf.mul_assoc (toll a), pend_toll hp ha.continuous, pend, MatOp.mul_diag_assoc]

variable [KitPt]

theorem clock_path (hm : MMaps (full 1) 1 opPath)
    (he : Harness.Exact opH sliceH) : Clock opPath where
  maps := hm
  dag := by rw [opPath, MatOp.dag_sub, senseTau_dag, he.dag]
  pend_comm := by
    rw [opPath, MatOp.mul_sub, MatOp.sub_mul, senseTau_comm,
      pend_comm (T := opH) (fun _ _ h => (he.narrow.entry h).1)]
  law hp ha := by
    rw [opPath, MatOp.sub_mul, MatOp.mul_sub, ← senseTau_law hp ha, toll_def,
      he.localTime.comm_scalar hp ha.continuous]
    abel

end

attribute [irreducible] pend spend

section

variable [Period] {D : Drum}

theorem clock_perturb [TimeAPI] (h : Clock D) {V : Drum} {S} (hm : MMaps 1 1 V)
    (hd : V† = V) (hv : pend ⊚ V = V ⊚ pend) (hs : LocalTime V S) :
    Clock (D + V) where
  maps := h.maps.add (hm.wmono (full.one_le zero_le_one) le_rfl)
  dag := by rw [MatOp.dag_add, h.dag, hd]
  pend_comm := by rw [MatOp.mul_add, MatOp.add_mul, h.pend_comm, hv]
  law hp ha := by
    rw [MatOp.add_mul, MatOp.mul_add, ← h.law hp ha, toll_def, hs.comm_scalar hp ha.continuous]
    abel

namespace Clock

variable {x : Wave}

theorem run_pend (h : Clock D) (hx : Fits (full 1) x) : D (pend x) = pend (D x) := by
  rw [← h.maps.mul_ap (pend_maps _) hx, ← h.pend_comm, (pend_maps _).mul_ap h.maps hx]

theorem run_toll [BaseAPI] (h : Clock D) {a : ℝ → ℂ}
    (hp : Function.Periodic a len) (ha : ContDiff ℝ 1 a) (hx : Fits (full 1) x) :
    D (toll a x) - toll a (D x) = pend (toll (deriv a) x) := by
  rw [← h.maps.mul_ap (toll_full hp ha) hx, ← (toll_mmaps ha.continuous).mul_ap h.maps hx,
    ← MatOp.sub_ap, h.law hp ha, (pend_maps _).mul_ap
      (toll_mmaps (ha.continuous_deriv le_rfl)) (floor1 hx)]

/-! ## The identity tested against a scalar time function -/

section
variable [BaseAPI] [TimeAPI] {a : ℝ → ℝ}

private theorem swap (h : Clock D) (hp : Function.Periodic (fun t => (a t : ℂ)) len)
    (ha : ContDiff ℝ 1 (fun t => (a t : ℂ))) (hx : Fits (full 1) x) :
    let A := toll (fun t => (a t : ℂ))
    pair (pend x) (D (A x) - A (D x)) =
      -pair (D x) (pend (A x)) - pair (pend (A x)) (D x) := by
  dsimp only
  rw [pair_sub_right]
  congr 1
  · rw [h.maps.law' ((toll_full hp ha).ap hx)
      (by rw [inv_one]; exact (pend_maps 1).ap (floor1 hx)), h.dag, h.run_pend hx, pend_pair_skew]
  · have hm := toll_mmaps ha.continuous
    rw [hm.law' (h.maps.ap hx)
      (by rw [inv_one]; exact (pend_maps 1).ap (floor1 hx)), toll_real,
      ← hm.mul_ap (pend_maps 1) (floor1 hx), ← pend_toll hp ha.continuous,
      (pend_maps 1).mul_ap hm (floor1 hx)]

theorem test (h : Clock D) (hp : Function.Periodic a len)
    (ha : ContDiff ℝ 1 a) (hx : Fits (full 1) x) :
    (∫ t, deriv a t * charge x t ∂timeVol) ≤
      2 * ‖pair (pend (toll (fun t => a t) x)) (D x)‖ := by
  let b : ℝ → ℂ := fun t => a t
  have hb : ContDiff ℝ 1 b := Complex.ofRealCLM.contDiff.comp ha
  have hbp : Function.Periodic b len := hp.comp Complex.ofReal
  have hd : deriv b = fun t => ((deriv a t : ℝ) : ℂ) :=
    funext fun t => ((ha.differentiable one_ne_zero t).hasDerivAt.ofReal_comp).deriv
  apply le_trans (le_abs_self _)
  rw [← Real.norm_eq_abs, ← Complex.norm_real,
    ← toll_pair (deriv_per hp) (ha.continuous_deriv le_rfl) hx, ← hd,
    ← pend_pair, ← h.run_toll hbp hb hx, h.swap hbp hb hx]
  refine (norm_sub_le ..).trans ?_
  rw [norm_neg, ← conj_pair, Complex.norm_conj, two_mul]

theorem point (h : Clock D) (hx : Fits (full 1) x) (c) :
    charge x c ≤ wnorm 1 x ^ 2 + 2 * (wnorm 1 x * wnorm 1 (D x)) := by
  rw [← charge_mass (floor1 hx)]
  apply (charge_reading hx).by_bounded
  intro a hp ha hnorm
  refine (h.test hp ha hx).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  refine Ball.pair_le_one ?_ (h.maps.ap hx).self

  have hc : Continuous (fun t => (a t : ℂ)) := by fun_prop
  have hm := toll_mbd hc (fun t => (Complex.norm_real _).le.trans (hnorm t))
  simpa only [one_mul] using (pend_mbd _).ap (hm.ap (floor1 hx).self)

/-! ## Fixed energy level -/

theorem point_atom (h : Clock D) (hx : Fits (full 1) x) (c) :
    edge x c ≤ 2 * Xatom D 1 x := by
  apply le_of_sq_le_sq _ (mul_nonneg zero_le_two (Xatom_nonneg ..))
  rw [Xatom, mul_pow, Real.sq_sqrt (mul_nonneg (wnorm_nonneg ..) (Xgraph_nonneg ..)),
    Xgraph, pathMass_one, one_mul]
  refine (h.point hx c).trans ?_
  linarith only [sq_nonneg (wnorm 1 x), mul_nonneg (wnorm_nonneg 1 x) (wnorm_nonneg 1 (D x))]

theorem energy (h : Clock D) (hx : Fits (full 1) x) (c) :
    edge x c ≤ 2 * X D x := by
  refine Xr_elim D 1 (edge · c) ?_ zero_le_two (fun _ hu => h.point_atom hu c) hx
  intro u v hu hv
  rw [edge_eq, map_add, Pi.add_apply, edge_eq, edge_eq]
  exact ((slice_fits hu c).self.add (slice_fits hv c).self).wnorm_le

theorem energy_ball (h : Clock D) (hx : Fits (full 1) x) (c) :
    Ball 1 (atTime x c) (2 * X D x) :=
  (slice_fits hx c).self.mono (by rw [← edge_eq]; exact h.energy hx c)

end

theorem dual (h : Clock D) (hx : Fits (full 1) x) : Xdual D (D x) ≤ X D x := by
  refine XdualR_D_le D 1 (fun _ => h.maps.ap) ?_ hx
  intro u v hu hv
  rw [h.maps.law' hv (by rw [inv_one]; exact floor1 hu), h.dag]

theorem pend_X (h : Clock D) (hx : Fits (full 1) x) : X D (pend x) ≤ X D x := by
  refine Xr_elim_one D 1 (fun x => X D (pend x)) ?_ ?_ hx
  · intro u v hu hv
    rw [map_add]
    exact Xr_add_le _ _ ((pend_maps _).ap hu) ((pend_maps _).ap hv)
  · intro u hu
    refine (Xr_le_atom _ _ ((pend_maps _).ap hu)).trans ?_
    unfold Xatom
    refine Real.sqrt_le_sqrt (mul_le_mul (pend_norm (floor1 hu)) ?_
      (Xgraph_nonneg ..) (wnorm_nonneg ..))
    rw [Xgraph, Xgraph, h.run_pend hu, pathMass_one, one_mul, one_mul]
    exact add_le_add (pend_norm (floor1 hu)) (pend_norm (h.maps.ap hu))

end Clock
end

/-! ## Estimating the multiplier action -/

theorem join_cost {a b x y C L g : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hl : L ≤ C * √(a*x) * b) (hr : L ≤ C * √(b*y) * a)
    (hg : g ≤ C * √(b*y) * x + C * √(a*x) * y) :
    √(L * g) ≤ 2 * C * √(a*x) * √(b*y) := by
  have e : √(C * a * (C * x)) = C * √(a*x) := by
    rw [mul_mul_mul_comm, ← sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC]
  calc
    _ ≤ √2 * √(C * a * (C * x)) * √(b*y) := by
      refine geom_prod (mul_nonneg hC ha) hb (mul_nonneg hC hx) hy hL (by rwa [e])
        (by rwa [← mul_assoc, mul_comm _ C]) ?_
      rwa [e, ← mul_assoc _ C, mul_comm _ C]
    _ ≤ _ := by
      rw [e, ← mul_assoc]
      gcongr
      exact Real.sqrt_le_iff.mpr (by norm_num)

theorem timeCost_nonneg [Period] (R a) : 0 ≤ timeCost R a := Real.sqrt_nonneg _

namespace Clock

variable [Period] [TimeAPI] [BaseAPI] {D : Drum} {a : ℝ → ℂ} {x : Wave}

theorem toll_atom (h : Clock D) (hp : Function.Periodic a len)
    (ha : ContDiff ℝ 1 a) (hx : Fits (full 1) x) (R : ℝ) :
    Xatom D R (toll a x) ≤ 4 * timeCost R a * Xatom D 1 x := by
  let A := 2 * timeCost R a
  let B := 2 * Xatom D 1 x
  have hA : 0 ≤ A := mul_nonneg zero_le_two (timeCost_nonneg ..)
  have hB : crest x ≤ B := crest_le (h.point_atom hx)
  have hm := pathMass_nonneg R
  have hl : MBd 1 1 (toll a) A := toll_mbd ha.continuous (time_eval R hp ha)
  have hr : wnorm 1 (toll a x) ≤ B * lpNorm a 2 timeVol :=
    (toll_norm hp ha.continuous hx).trans (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hB lpNorm_nonneg)
  rw [show (4 : ℝ) = 2 * 2 by norm_num, timeCost, Xatom, Xatom]
  refine join_cost lpNorm_nonneg (wnorm_nonneg ..)
    (add_nonneg (mul_nonneg hm lpNorm_nonneg) lpNorm_nonneg) (Xgraph_nonneg ..)
    zero_le_two (wnorm_nonneg ..) (hl.ap (floor1 hx).self).wnorm_le hr ?_
  have h₁ : Ball 1 (toll (deriv a) x) (B * lpNorm (deriv a) 2 timeVol) := by
    have hc := ha.continuous_deriv le_rfl
    refine ((toll_mmaps hc).ap (floor1 hx)).self.mono ((toll_norm (deriv_per hp) hc hx).trans ?_)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hB lpNorm_nonneg
  have h₂ := ((pend_mbd 1).ap h₁).add (hl.ap (h.maps.ap hx).self)
  rw [← h.run_toll hp ha hx, sub_add_cancel, one_mul] at h₂
  change Xgraph _ _ _ ≤ B * _ + A * _
  rw [Xgraph, mul_add B, add_assoc, mul_left_comm B]
  refine add_le_add (mul_le_mul_of_nonneg_left hr hm) (h₂.wnorm_le.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hA)))
  rw [Xgraph]
  exact le_add_of_nonneg_left (mul_nonneg (pathMass_nonneg _) (wnorm_nonneg ..))

theorem toll_path (h : Clock D) (hp : Function.Periodic a len)
    (ha : ContDiff ℝ 1 a) (hx : Fits (full 1) x) (R) :
    Xr D R (toll a x) ≤ 16 * timeCost R a * X D x := by
  have hc := timeCost_nonneg R a
  have hm := toll_full hp ha
  refine Xr_elim D 1 (fun x => Xr D R (toll a x)) ?_ (by positivity) ?_ hx
  · intro u v hu hv
    rw [map_add]
    exact Xr_add_le _ _ (hm.ap hu) (hm.ap hv)
  · intro u hu
    exact (Xr_le_atom D R (hm.ap hu)).trans ((h.toll_atom hp ha hu R).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hc) (Xatom_nonneg ..)))

/-! ## Energy recovery -/

theorem recover_sq (h : Clock D) {F : Drum} (hf : Clock F)
    (hx : Fits (full 1) x) (n : ℕ) :
    crest x ^ 2 ≤ wnorm 1 x ^ 2 + n * (128 * X D x * Xdual D (F x)) +
      √(1 / 2 ^ n) * (64 * wnorm (full 1) x ^ 2) := by
  rw [← charge_mass (floor1 hx)]
  apply crest_sq_le (crest_nonneg hx)
  apply (charge_reading hx).by_cost
  intro a hp ha hcost
  have bp : Function.Periodic (fun t => (a t : ℂ)) len := hp.comp Complex.ofReal
  have bc : ContDiff ℝ 1 (fun t => (a t : ℂ)) := Complex.ofRealCLM.contDiff.comp ha
  have hb := (toll_full bp bc).ap hx
  refine (hf.test hp ha hx).trans ?_
  rw [show (128 : ℝ) = 2 * (16 * 4) by norm_num, mul_assoc 2, mul_assoc 2]
  refine mul_le_mul_of_nonneg_left ((pair_le_Xr D 1 ((pend_maps _).ap hb) (hf.maps.ap hx)).trans
    (mul_le_mul_of_nonneg_right ?_ (XdualR_nonneg ..))) zero_le_two
  exact (h.pend_X hb).trans ((h.toll_path bp bc hx 1).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcost (by norm_num)) (Xr_nonneg ..)))

end Clock

variable [Request] [Design] [Scene]

theorem recover_crest [TimeAPI] [BaseAPI] {D F : Hy Drum}
    (h : Ev (Clock D)) (hf : Ev (Clock F))
    {x : Hy Wave} (hx : OBall coarse (full 1) x 1) (k : ℝ) :
    crest x ^ 2 ≲[faint] wnorm 1 x ^ 2 + X D x * Xdual D (F x) + m ^ k := by
  have hx' := hx.fits
  have hp : 64 * wnorm (full 1) x ^ 2 ≲[coarse] 1 := by aprice [hx.norm]
  have he : crest x ^ 2 ≲[faint]
      wnorm 1 x ^ 2 + steps * (128 * X D x * Xdual D (F x)) +
        √(1 / 2 ^ steps) * (64 * wnorm (full 1) x ^ 2) := by
    refine .of_le (.of_forall (sq_nonneg _)) ?_
    filter_upwards [h, hf, hx'] with i h f x using h.recover_sq f x steps
  have h1 : Ev (0 ≤ X D x) := .of_forall (Xr_nonneg ..)
  have h2 : Ev (0 ≤ Xdual D (F x)) := .of_forall (XdualR_nonneg ..)
  apply he.trans
  aprice [h1, h2, steps_faint, floor_pos k,
    steps_tail (h := 1) hp (.of_forall ⟨zero_lt_one, le_rfl⟩) k]

/-! ## Dual testing on regular paths -/

section

open Years

omit [Request] [Design] [Scene] in
private theorem low_ball [Period] {r : ℝ} (hr : 1 ≤ r) {x : Wave} (hx : Ball 1 x 1) (s : ℝ) :
    Ball (full s) (x - hicut r x) (2 * (2 * r) ^ |s|) := by
  have hr' : 0 < r := zero_lt_one.trans_le hr
  have hy : Ball 1 (x - hicut r x) 2 :=
    (hx.sub ((mbd_hicut 1 r).ap hx)).mono (by norm_num)
  rw [mul_comm]
  apply hy.dom_mul (Real.rpow_nonneg (by positivity) _)
  intro i
  rw [full_apply]
  rcases le_total (2*r) (lam i.1) with h | h
  · rw [Pi.sub_apply, hicut_one hr' x h, sub_self, norm_zero, mul_zero, mul_zero, mul_zero]
  · have hn : lam i.1 ^ s ≤ (2*r) ^ |s| :=
      (Real.rpow_le_rpow_of_exponent_le (one_le_lam _) (le_abs_self s)).trans
        (Real.rpow_le_rpow (lam_pos _).le h (abs_nonneg _))
    simpa using mul_le_mul_of_nonneg_right hn (norm_nonneg ((x - hicut r x) i))

omit [Request] [Design] [Scene] in
private theorem low_pair [Period] {r A : ℝ} (hr : 1 ≤ r)
    {x : Wave} (hx : Ball 1 x 1) {f : Wave} (hf : Ball (full 1) f (r * |A|))
    (c : ℝ) (hc : 1 ≤ c) :
    ‖pair x f‖ ≤ |A| + c * ‖pair (c⁻¹ • (x - hicut r x)) f‖ := by
  have hr' : 0 < r := zero_lt_one.trans_le hr
  have hc' : 0 < c := zero_lt_one.trans_le hc
  have b := hx.pair_le_one ((mbd_hicut_one hr').ap hf)
  rw [one_mul, inv_mul_cancel_left₀ hr'.ne'] at b
  have add : pair x f = pair x (hicut r f) + pair (x - hicut r x) f := by
    rw [pair_sub_left, (mbd_hicut 1 r).maps.law hx.fits (by rw [inv_one]; exact floor1 hf.fits),
      dag_hicut, add_sub_cancel]
  rw [add, pair_rsmul_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    mul_inv_cancel_left₀ hc'.ne']
  exact (norm_add_le ..).trans (add_le_add b le_rfl)

variable [Kit] [GraphAPI] [SpectralAPI]

theorem dual_test {f : Hy Wave} (hf : OBall coarse (full 1) f 1)
    {A : Hy ℝ} (hA : 1 ≲[coarse] A)
    (h : ∀ x : Hy Wave, (∀ s : ℝ, OBall coarse (full s) x 1) → Ev (X opPath x ≤ 1) →
      ‖pair x f‖ ≲[faint] A) :
    Xdual opPath f ≲[faint] A := by
  obtain ⟨C, hC, hpos, hcf⟩ := hf.norm.trans hA
  let r : Hy ℝ := 1 + C
  have hr : Ev (1 ≤ r) := hpos.mono fun hp => le_add_of_nonneg_right hp.le
  have hr' : Ev (0 < r) := hr.mono fun h => zero_lt_one.trans_le h
  have hrp : r ≲[coarse] 1 := .add .rfl (coarse.bound_one.mpr hC)
  have hrf : Ev (Ball (full 1) f (r * |A|)) := by
    filter_upwards [hf.fits, hcf] with i hf hi
    exact hf.self.mono (((le_abs_self _).trans hi).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (abs_nonneg _)))
  apply XdualR_le_unit_budget
  intro x hx hn
  have hxb : Ev (Ball 1 x 1) := by
    filter_upwards [hx, hn] with i hx hn
    exact (floor1 hx).self.mono ((wnorm_le_Xr opPath 1 hx).trans hn)

  let c : Hy ℝ := 1 + X opPath (hicut r x)
  have hc : Ev (1 ≤ c) := .of_forall (le_add_of_nonneg_right (Xr_nonneg ..))
  have hc' : c ≲[faint] 1 := by
    apply Budget.Bound.add .rfl
    refine .mono ?_ faint.base_le
    refine ((steady_hicut hr').bound 1 hx).trans ?_
    simpa only [one_mul] using (Budget.Bound.of_le (b := .base) (.of_forall (Xr_nonneg ..)) hn)
  let y : Hy Wave := c⁻¹ • (x - hicut r x)
  have hy : Ev (X opPath y ≤ 1) := by
    filter_upwards [hx, hn, hc] with i hx hn hc
    have hp := zero_lt_one.trans_le hc
    unfold y X
    rw [Xr_rsmul, abs_of_pos (inv_pos.mpr hp), inv_mul_le_iff₀ hp, mul_one]
    exact (Xr_sub_le _ _ hx ((mbd_hicut _ _).maps.ap hx)).trans (add_le_add hn le_rfl)
  have hyp (s : ℝ) : OBall coarse (full s) y 1 := by
    have hb : Ev (Ball (full s) y (2 * (2 * r) ^ |s|)) := by
      filter_upwards [hr, hc, hxb] with i hr hc hx
      have hl := low_ball hr hx s
      apply (hl.rsmul _).mono
      rw [abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le hc))]
      exact mul_le_of_le_one_left hl.nonneg (inv_le_one_of_one_le₀ hc)
    exact (RBall.of_ball hb).trans (by aprice [hrp, hr])
  have est : ‖pair x f‖ ≲[faint] |A| + c * ‖pair y f‖ := by
    refine .of_le (.of_forall (norm_nonneg _)) ?_
    filter_upwards [hr, hc, hxb, hrf] with i hr hc hx hf using low_pair hr hx hf _ hc
  exact est.trans (by aprice [hc', h y hyp hy])

end

/-! ## The energy API for the chosen action -/

variable [Kit] [GraphAPI]

theorem path_omb : OMB .base (full 1) 1 opPath 1 := by
  simpa [Lane.wt] using shift_path.bound 0

section

variable [JointAPI] [TimeAPI] [BaseAPI] [Stage] [Harness.Path]

theorem path_clock : Ev (Clock opPath) := by
  filter_upwards [Harness.Path.tension.regular, path_omb.maps]
    with i he hm using clock_path hm he

theorem energyThm [SpectralAPI] : EnergyAPI where
  energy := path_clock.mono fun h _ => h.energy_ball
  dual := path_clock.mono fun h _ => h.dual
  time := path_clock.mono fun h R _ hp ha _ hx => by
    dsimp only
    rw [← toll_def]
    exact ⟨(toll_full hp ha).ap hx, h.toll_path hp ha hx R⟩
  dual_test := dual_test

end

end Path
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Front.Path.energyThm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front
