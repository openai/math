module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Log.Abel.Dyadic
public import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.AbelSummation

/-!
# Abel summation and ordered convergence of the first powers
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Log.Abel

open Sums MeasureTheory Filter Set Real
open scoped Topology

def weight (s : ℂ) (y : ℝ) := Complex.exp (-s * log y) / log y
def weight' (s : ℂ) (y : ℝ) := - (s + (log y : ℂ)⁻¹) * weight s y * (y:ℂ)⁻¹

variable {σ y : ℝ} {s : ℂ}

lemma log_half (hy : 2 ≤ y) : 1/2 ≤ log y :=
  calc
    _ = 1 - (2:ℝ)⁻¹ := by norm_num
    _ ≤ log 2 := one_sub_inv_le_log_of_pos (by norm_num)
    _ ≤ _ := log_le_log (by norm_num) hy

lemma log_pos (hy : 2 ≤ y) : 0 < log y := Real.log_pos (by linarith)
lemma log_ne (hy : 2 ≤ y) : (log y : ℂ) ≠ 0 := by exact_mod_cast (log_pos hy).ne'

lemma weight_deriv (s : ℂ) (hy : 2 ≤ y) : HasDerivAt (weight s) (weight' s y) y := by
  have hl := (hasDerivAt_log (x := y) (by positivity)).ofReal_comp
  convert! ((hl.const_mul (-s)).cexp.div hl (log_ne hy)) using 1
  have := log_ne hy
  rw [weight', weight, Complex.ofReal_inv]
  field_simp
  ring

lemma continuous_deriv (s : ℂ) : ContinuousOn (deriv (weight s)) (Ici 2) := by
  have hc : ContinuousOn (weight' s) (Ici 2) := by
    have hw : ContinuousOn (weight s) (Ici 2) :=
      fun _ hy ↦ (weight_deriv s hy).continuousAt.continuousWithinAt
    have hl : ContinuousOn (fun y ↦ (log y : ℂ)) (Ici 2) :=
      Complex.continuous_ofReal.comp_continuousOn (continuousOn_id.log (fun y (hy : 2 ≤ y) ↦ (show y ≠ 0 by positivity)))
    exact ((continuousOn_const.add (hl.inv₀ (fun _ hy ↦ log_ne hy))).neg.mul hw).mul
      (Complex.continuous_ofReal.continuousOn.inv₀ (fun y (hy : 2 ≤ y) ↦ by
        exact_mod_cast (show y ≠ 0 by positivity)))
  exact hc.congr fun _ hy ↦ (weight_deriv s hy).deriv

lemma weight_le (hy : 2 ≤ y) (hs : σ ≤ s.re) : ‖weight s y‖ ≤ y^(-σ) / log y := by
  rw [weight, norm_div, Complex.norm_real, Real.norm_of_nonneg (log_pos hy).le, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [mul_comm, ← rpow_def_of_pos (by positivity)]
  gcongr
  · exact (log_pos hy).le
  · linarith

lemma weight'_le {M : ℝ} (hy : 2 ≤ y) (hs : σ ≤ s.re) (hM : ‖s‖ ≤ M) :
    ‖weight' s y‖ ≤ (M+2)*2 * y^(-σ-1) := by
  have hl : (log y)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (log_pos hy) (by norm_num)]; simpa using log_half hy
  have hm : 0 ≤ M := (norm_nonneg _).trans hM
  have hy0 : 0 < y := by positivity
  rw [weight', norm_mul, norm_mul, norm_neg, norm_inv, Complex.norm_real, Real.norm_of_nonneg hy0.le]
  calc
    _ ≤ (M+2) * (y^(-σ) * 2) * y⁻¹ := by
        gcongr ?_ * ?_ * _
        · apply (norm_add_le ..).trans
          rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (log_pos hy).le]
          exact add_le_add hM hl
        · apply (weight_le hy hs).trans
          rw [div_eq_mul_inv]
          gcongr
    _ = _ := by rw [rpow_sub hy0, rpow_one]; ring

variable (d : ℕ → ℂ)

def front (y : ℝ) (s : ℂ) := ∑ n ∈ Finset.Icc 0 ⌊y⌋₊, d n * (n:ℂ)^(-s)
def edge (y : ℝ) (s : ℂ) := weight s y * S d 0 0 y
def kernel (s : ℂ) (y : ℝ) := weight' s y * S d 0 0 y
def limit (s : ℂ) := -(∫ y in Ioi (2:ℝ), kernel d s y)

lemma S_eq (hy : 2 ≤ y) :
    S d 0 0 y = ∑ n ∈ Finset.Icc 0 ⌊y⌋₊, (log (n:ℝ) : ℂ) * d n := by
  rw [S, zero_mul, sub_zero, finsum_mem_eq_finite_toFinset_sum _ (finite_initial y)]
  apply Finset.sum_subset
  · intro n hn
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_floor (((finite_initial y).mem_toFinset).mp hn).2⟩
  · intro n hn hout
    have hng : (n:ℝ) ≤ y := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hn).2
    have : n < 2 := not_le.mp fun hb ↦ hout ((finite_initial y).mem_toFinset.mpr ⟨hb,hng⟩)
    interval_cases n <;> simp

variable {d}

lemma regular (hd : ∀ n, n < 2 → d n = 0) (hy : 2 ≤ y) (s : ℂ) :
    front d y s - edge d y s = -(∫ x in Ioc 2 y, kernel d s x) := by
  rw [sub_eq_iff_eq_add, add_comm, ← sub_eq_add_neg]
  have h1 (n : ℕ) :
      d n * (n:ℂ)^(-s) = weight s n * ((log n : ℂ) * d n) := by
    rcases lt_or_ge n 2 with hn|hn
    · simp [hd n hn]
    · have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (show n ≠ 0 by omega)), weight,
        ← mul_assoc, div_mul_cancel₀ _ (log_ne hn'), Complex.ofReal_log (by positivity),
        Complex.ofReal_natCast, mul_comm (-s), mul_comm (d n)]
  rw [front, Finset.sum_congr rfl (fun n _ ↦ h1 n),
    sum_mul_eq_sub_integral_mul₁ (fun n ↦ (log n : ℂ) * d n)
      (by simp) (by simp) y (fun x hx ↦ (weight_deriv s hx.1).differentiableAt)
      (((continuous_deriv s).mono Icc_subset_Ici_self).integrableOn_Icc),
    edge, S_eq d hy]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by
    rw [kernel, S_eq d hx.1.le, (weight_deriv s hx.1.le).deriv]

lemma diff_regular (hd : ∀ n, n < 2 → d n = 0) (y : ℝ) :
    Differentiable ℂ (front d y - edge d y) := by
  apply Differentiable.sub
  · apply Differentiable.fun_sum
    intro n _
    rcases eq_or_ne n 0 with rfl|hn
    · simp [hd _ (by omega : 0 < 2)]
    exact (differentiable_id.neg.const_cpow (.inl (by exact_mod_cast hn))).const_mul _
  · exact (((differentiable_id.neg.mul_const _).cexp).div_const _).mul_const _

lemma front_tendsto {A : ℂ} (hs : HasSum (fun n ↦ d n * (n:ℂ)^(-s)) A) :
    Tendsto (fun y ↦ front d y s) atTop (𝓝 A) := by
  have ht : Tendsto (fun y : ℝ ↦ ⌊y⌋₊+1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp tendsto_nat_floor_atTop
  refine (hs.tendsto_sum_nat.comp ht).congr (fun y ↦ ?_)
  have he : Finset.range (⌊y⌋₊+1) = Finset.Icc 0 ⌊y⌋₊ := by ext; simp
  simp [front, he]

def region (a : ℝ) := {z : ℂ | a < z.re}

lemma isOpen_region (a : ℝ) : IsOpen (region a) :=
  isOpen_lt continuous_const Complex.continuous_re

lemma region_mono {a b : ℝ} (h : a ≤ b) : region b ⊆ region a :=
  fun _ hz ↦ lt_of_le_of_lt h hz

variable {D : ℝ} {l : Filter ℝ}

lemma tendsto_regular (hd : ∀ n, n < 2 → d n = 0) (h : Input d D) (hl : l ≤ atTop) :
    TendstoLocallyUniformlyOn (front d - edge d) (limit d) l (region D) := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε s hs
  change D < s.re at hs
  obtain ⟨σ,hσ,hσs⟩ := exists_between hs
  obtain ⟨M,hM⟩ := exists_gt ‖s‖
  let g (x : ℝ) := (M+2)*2 * major d σ x
  have hig : IntegrableOn g (Ioi 2) := (h.integrable_major hσ).const_mul _
  have ht : Tendsto (fun y ↦ ∫ x in Ioi y, g x) atTop (𝓝 0) := tendsto_integral_Ioi_zero tendsto_id
  refine ⟨region σ ∩ {z | ‖z‖ < M}, mem_nhdsWithin_of_mem_nhds
    (((isOpen_region σ).inter (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨hσs,hM⟩),
    Eventually.filter_mono hl ?_⟩
  filter_upwards [eventually_ge_atTop 2, ht.eventually (gt_mem_nhds hε)] with y hy hy'
  intro z hz
  have hb (x : ℝ) (hx : 2 ≤ x) : ‖kernel d z x‖ ≤ g x := by
    rw [kernel, norm_mul]
    unfold g major
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (weight'_le hx (le_of_lt hz.1) (le_of_lt hz.2)) (norm_nonneg _)
  have hm : Measurable (kernel d z) := by
    unfold kernel
    refine Measurable.mul ?_ (S_measurable d 0 0)
    unfold weight' weight
    fun_prop
  have hi : IntegrableOn (kernel d z) (Ioi 2) :=
    hig.mono' hm.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ hb x (le_of_lt hx))
  rw [limit, Pi.sub_apply, Pi.sub_apply, regular hd hy, dist_neg_neg, dist_eq_norm,
    ← intervalIntegral.integral_of_le hy, ← intervalIntegral.integral_Ioi_sub_Ioi hi hy,
    sub_sub_cancel]
  exact (norm_integral_le_of_norm_le (hig.mono_set (Ioi_subset_Ioi hy))
    ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ hb x (hy.trans (le_of_lt hx)))).trans_lt hy'

lemma analytic_limit (hd : ∀ n, n < 2 → d n = 0) (h : Input d D) :
    AnalyticOnNhd ℂ (limit d) (region D) := by
  have ho := isOpen_region D
  exact ((tendsto_regular hd h le_rfl).differentiableOn
    (.of_forall fun y ↦ (diff_regular hd y).differentiableOn) ho).analyticOnNhd ho

variable {A : ℝ}

lemma Boundary.tendsto_edge (hb : Boundary d A l) (hl : l ≤ atTop) :
    TendstoLocallyUniformlyOn (edge d) 0 l (region A) := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε s hs
  change A < s.re at hs
  obtain ⟨σ,hσ,hσs⟩ := exists_between hs
  let η := (σ-A)/2
  have hη : 0 < η := half_pos (sub_pos.mpr hσ)
  obtain ⟨C,_,hb⟩ := hb η hη
  have ht : Tendsto (fun y ↦ C*y^(-η)) l (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hη).const_mul C).mono_left hl
  refine ⟨region σ, mem_nhdsWithin_of_mem_nhds ((isOpen_region σ).mem_nhds hσs), ?_⟩
  filter_upwards [hb, (eventually_ge_atTop 2).filter_mono hl, ht.eventually (gt_mem_nhds hε)]
    with y hy hy' he
  intro z hz
  have hy0 : 0 < y := by positivity
  have hly := log_pos hy'
  rw [Pi.zero_apply, dist_zero_left, edge, norm_mul]
  calc
    _ ≤ (y^(-σ) / log y) * (log y * (C * y^(A+η))) :=
      mul_le_mul (weight_le hy' (le_of_lt hz)) hy (norm_nonneg _) (by positivity)
    _ = C*y^(-η) := by
      rw [← mul_assoc, div_mul_cancel₀ _ hly.ne', mul_left_comm, ← rpow_add hy0]
      rw [show -σ+(A+η) = -η by unfold η; ring]
    _ < ε := he

lemma tendsto_front (hd : ∀ n, n < 2 → d n = 0) (h : Input d D) (hb : Boundary d A l)
    (hl : l ≤ atTop) (ha : D ≤ A) :
    TendstoLocallyUniformlyOn (front d) (limit d) l (region A) := by
  simpa using ((tendsto_regular hd h hl).mono (region_mono ha)).add (hb.tendsto_edge hl)

lemma limit_eq {α : ℝ} {f : ℂ → ℂ} (hd : ∀ n, n < 2 → d n = 0)
    (h : Thresholds d α D A)
    (ha : AnalyticOnNhd ℂ f (region (α+1/2)))
    (hr : ∀ s : ℂ, α+1 < s.re → HasSum (fun n ↦ d n * (n:ℂ)^(-s)) (f s)) :
    EqOn (limit d) f (region D) := by
  have ht := tendsto_front hd h.toInput h.all le_rfl h.mid
  obtain ⟨t,ht'⟩ := exists_gt (α+1)
  refine (analytic_limit hd h.toInput).eqOn_of_preconnected_of_eventuallyEq
    (ha.mono (region_mono h.lo)) (convex_halfSpace_gt Complex.reCLM.isLinear D).isPreconnected
    (z₀ := t) ((h.mid.trans h.hi).trans_lt ht') ?_
  filter_upwards [(isOpen_region (α+1)).mem_nhds (show (t:ℂ) ∈ _ from ht')] with s hs
  exact tendsto_nhds_unique (ht.tendsto_at (region_mono h.hi hs)) (front_tendsto (hr s hs))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Log.Abel
