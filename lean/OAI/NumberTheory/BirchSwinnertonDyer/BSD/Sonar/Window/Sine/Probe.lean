module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Window.Sine.Sine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut.Banker
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Window
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut.Coffer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut.ShoalEnergy


set_option autoImplicit false

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Window.Sine

open BSDSpec BSDSpec.Sonar Windows Cut
open Real MeasureTheory Filter Set
open scoped Topology

variable {m : ℂ → ℝ} {δ : ℝ} (h : Shoal m δ)

/-! ## The test -/

@[expose] def probe (F : ℝ → ℝ) (y H : ℝ) : ℝ :=
  (∫ t in (-1:ℝ)..1, F (y+t) * kernel H t) / total H

private theorem probe_series {F : ℝ → ℝ} (hf : Render h F) {y : ℝ} (hy : 1 < y) (H : ℝ) :
    HasSum (fun z => slice m z y * (multiplier H z / total H)) (probe F y H : ℂ) := by
  let g := fun t => (kernel H (t-y) : ℂ)
  have k := hf.integral (a := y + -1) (b := y+1) (by linarith) (by linarith)
    (g := g) (by unfold g; have := continuous_kernel H; fun_prop)
  simp only [← intervalIntegral.integral_comp_add_left, g, add_sub_cancel_left] at k
  rw [probe, Complex.ofReal_div, ← intervalIntegral.integral_ofReal]
  simp only [Complex.ofReal_mul]
  refine (k.div_const _).congr_fun (fun z => ?_)
  rw [← mul_div_assoc, multiplier, ← intervalIntegral.integral_const_mul]
  simp only [slice, Complex.ofReal_add, mul_add, Complex.exp_add]
  congr 2; ext; ring

/-! ## Summing at the endpoints -/

private theorem endpoint_slab (p : 0 ≤ δ) {H : ℝ} (hH : 2 ≤ H) :
    ∃ n, price δ n ≤ 2 * exp 1 * ((log H + 1)^δ / H) ∧
      ∀ z, gap H z ≤ H/4 → Slab n z := by
  let x := 3/4 * H
  have hp : 0 < H := by linarith
  have ln := log_nonneg (by linarith : 1 ≤ H)
  have hx : 1 ≤ x := by unfold x; linarith
  have hx' : x ≤ H := by unfold x; linarith
  let n := ⌊log x⌋₊
  have hl : (n : ℝ) ≤ log x := Nat.floor_le (log_nonneg hx)
  have hl' : exp n ≤ x := (le_log_iff_exp_le (by positivity)).mp hl
  have hu : x ≤ exp (n+1) := (log_le_iff_le_exp (by positivity)).mp
    (Nat.lt_floor_add_one _).le
  refine ⟨n, ?_, fun z hz => ?_⟩
  · rw [price, mul_div_left_comm]
    have := hl.trans (log_le_log (by positivity) hx')
    gcongr
    rw [exp_neg, le_div_iff₀ hp, inv_mul_le_iff₀ (exp_pos _), mul_left_comm, ← exp_add]
    unfold x at hu
    linarith
  · obtain ⟨ll, uu⟩ := abs_le.mp hz
    constructor
    · rw [show (n : ℝ) + 2 = n+1+1 by ring, exp_add (_ + 1)]
      refine le_trans ?_ (mul_le_mul hu exp_one_gt_two.le (by norm_num) (exp_pos _).le)
      unfold x; linarith
    · unfold x at hl'
      linarith [Complex.abs_im_le_norm z]

include h

private theorem gap_row :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (H : ℝ) (n : ℕ) (s : Finset ℂ), (∀ z ∈ s, Slab n z) →
      ∑ z ∈ s, weight m 1 z / (1 + gap H z)^2 ≤ C * price δ n := by
  obtain ⟨C, hC, k⟩ := h.row one_pos
  refine ⟨2*C, by positivity, fun H n s hs => ?_⟩
  rw [two_mul, add_mul]
  specialize k n s hs
  refine le_trans ?_ (add_le_add (k H) (k (-H)))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  have : 0 ≤ weight m 1 z := weight_nonneg
  have hg : 0 ≤ gap H z := abs_nonneg _
  rw [div_eq_mul_inv, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ this
  have he : gap H z ^ 2 = (|z.im| - H)^2 := sq_abs _
  rcases le_total 0 z.im with h|h
  · rw [abs_of_nonneg h] at he
    exact le_add_of_le_of_nonneg (inv_anti₀ (by positivity) (by linarith)) (by positivity)
  · rw [abs_of_nonpos h] at he
    exact le_add_of_nonneg_of_le (by positivity) (inv_anti₀ (by positivity) (by linarith))

/-- Cost summed with rapid decay in distance to the endpoints. -/
private theorem endpoint :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (H : ℝ), 2 ≤ H → ∀ (s : Finset ℂ),
      ∑ z ∈ s, weight m 1 z / (1 + gap H z)^3 ≤ C * ((log H + 1)^δ / H) := by
  obtain ⟨C, hC, k⟩ := gap_row h
  let B := C * ∑' n, price δ n
  have hB : 0 ≤ B := mul_nonneg hC (tsum_nonneg (price_nonneg δ))
  have hs : Summable (price δ) := by simpa using! summable_poly δ one_pos
  refine ⟨C * (2 * exp 1) + 4*B, by positivity, fun H hH s => ?_⟩
  have hp : 0 < H := by positivity
  have ln := log_nonneg (by linarith : 1 ≤ H)
  obtain ⟨n, hn, near⟩ := endpoint_slab h.nonneg hH
  rw [← Finset.sum_filter_add_sum_filter_not s (fun z => gap H z ≤ H/4), add_mul]
  refine add_le_add ?_ ?_
  · rw [mul_assoc]
    refine le_trans ?_ ((k H n (s.filter _) (fun z hz => near z (Finset.mem_filter.mp hz).2)).trans
      (mul_le_mul_of_nonneg_left hn hC))
    refine Finset.sum_le_sum fun z _ => ?_
    have : 0 ≤ weight m 1 z := weight_nonneg
    have : 0 ≤ gap H z := abs_nonneg _
    gcongr <;> linarith
  · rw [mul_comm 4 B, mul_assoc B]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (group_tsum (s := s.filter (fun z => ¬gap H z ≤ H/4))
      shell hs (price_nonneg _) hC
      (fun n r hr => k H n r (fun z hz => (hr z hz).2 ▸ slab_shell z))) (by positivity))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun z hz => ?_
    have := not_le.mp (Finset.mem_filter.mp hz).2
    have : 0 ≤ weight m 1 z := weight_nonneg
    have : 0 ≤ gap H z := abs_nonneg _
    rw [pow_succ, ← div_div, div_eq_mul_one_div (_ / _) (1 + _)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc
      _ ≤ 1 / (H/4) := one_div_le_one_div_of_le (by positivity) (by linarith)
      _ = 4 * (1 / H) := by field_simp
      _ ≤ _ := by
        gcongr
        exact one_le_rpow (by linarith) h.nonneg

@[expose] def levelCut (m : ℂ → ℝ) (y H : ℝ) (z : ℂ) : ℂ :=
  if |z.im| ≤ H then slice m z y else 0

private theorem replacing :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (H y : ℝ), 2 ≤ H → 1 ≤ total H → 2 ≤ y → ∀ (s : Finset ℂ),
      ∑ z ∈ s, ‖slice m z y * (multiplier H z / total H) - levelCut m y H z‖ ≤
        C * ((log H + 1)^δ / H) := by
  obtain ⟨C, hC, k⟩ := endpoint h
  obtain ⟨D, hD, d⟩ := discrepancy 3
  refine ⟨D*C, by positivity, fun H y hH ht hy s => ?_⟩
  have pt : 0 < total H := by positivity
  have nt : (total H : ℂ) ≠ 0 := by exact_mod_cast pt.ne'
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (k H hH s) hD)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun z _ => ?_)
  rw [show levelCut m y H z =
    slice m z y * ((if |z.im| ≤ H then (total H : ℂ) else 0) / total H) by
      unfold levelCut; split_ifs <;> simp [nt],
    ← mul_sub, ← sub_div, norm_mul, norm_div, Complex.norm_real, norm_of_nonneg pt.le]
  refine (mul_le_mul_of_nonneg_left
    ((div_le_self (norm_nonneg _) ht).trans (d H (by positivity) z)) (norm_nonneg _)).trans ?_
  have : 0 ≤ gap H z := abs_nonneg _
  rw [← mul_div_assoc, ← mul_div_assoc, mul_left_comm]
  gcongr
  by_cases hz : m z = 0
  · simp [slice_zero hz, weight_zero hz]
  · rw [slice, weight, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, mul_assoc, ← exp_add]
    have hz' := h.left z hz
    rw [abs_of_nonpos hz']
    gcongr
    nlinarith

/-! ## Depth cut and consequence -/

omit h

theorem bandwidth_ge {y : ℝ} (hy : 1 ≤ y) : exp (y/2) ≤ bandwidth y :=
  le_mul_of_one_le_right (exp_pos _).le (one_le_pow₀ hy)

theorem bandwidth_tendsto : Tendsto bandwidth atTop atTop :=
  tendsto_atTop_mono' atTop ((eventually_ge_atTop 1).mono (fun _ => bandwidth_ge))
    (tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (by norm_num)))

theorem log_bandwidth {y : ℝ} (hy : 1 ≤ y) : log (bandwidth y) ≤ 4*y := by
  have hp : 0 < y := by positivity
  rw [bandwidth, log_mul (by positivity) (by positivity), log_exp, log_pow]
  push_cast
  linarith [log_le_sub_one_of_pos hp]

@[expose] def depth (y : ℝ) : ℝ := 3 * log y / y

@[expose] def depthCut (m : ℂ → ℝ) (y a H : ℝ) (z : ℂ) : ℂ :=
  if -a ≤ z.re ∧ z.re ≤ 0 ∧ |z.im| ≤ H then slice m z y else 0

include h in
theorem depthCut_sum (y a H : ℝ) :
    HasSum (depthCut m y a H) (rectangle m y a H) := by
  change HasSum _ (∑ᶠ z, depthCut m y a H z)
  have fin : (Function.support (depthCut m y a H)).Finite := by
    refine (h.finite _ (isCompact_closedBall (0 : ℂ) (a + H))).subset (fun z hz => ?_)
    rw [Function.mem_support, depthCut] at hz
    split_ifs at hz with k
    · refine ⟨?_, fun hm => hz (slice_zero hm _)⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have : |z.re| ≤ a := by rw [abs_of_nonpos k.2.1]; linarith [k.1]
      exact (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add this k.2.2)
    · contradiction
  rw [finsum_eq_sum_of_support_subset _ (s := fin.toFinset)
    (fun _ => fin.mem_toFinset.mpr)]
  exact hasSum_sum_of_ne_finset_zero (fun z hz => by
    simpa [Function.mem_support] using mt fin.mem_toFinset.mpr hz)

private theorem drop {z : ℂ} {y : ℝ} (hy : 1 ≤ y) (hz : z.re ≤ -(depth y)) :
    ‖slice m z y‖ ≤ (exp 3 / y^3) * weight m 1 z := by
  rw [slice, weight, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, mul_left_comm]
  gcongr
  have hp : 0 < y := by positivity
  rw [show y ^ 3 = exp (3 * log y) by
      rw [show (3:ℝ) = (3:ℕ) by norm_num, exp_nat_mul, exp_log hp],
    ← exp_sub, ← exp_add, exp_le_exp]
  have d1 : depth y ≤ 3 := by
    rw [depth, div_le_iff₀ hp]; linarith [log_le_sub_one_of_pos hp]
  have d2 : depth y * y = 3 * log y := div_mul_cancel₀ _ hp.ne'
  linarith [mul_le_mul_of_nonneg_right hz (sub_nonneg.mpr hy)]

include h

theorem shedding (k : Taut m δ) :
    ∃ C : ℝ, ∀ᶠ y : ℝ in atTop, ∀ W, HasSum (levelCut m y (bandwidth y)) W →
      ‖W - stripSum m y‖ ≤ C / y := by
  obtain ⟨C, hC, k⟩ := h.low k one_pos
  refine ⟨exp 3 * C * 4^2, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with y hy W r
  let a := depth y
  let H := bandwidth y
  refine le_of_tendsto (r.sub (depthCut_sum h y a H)).norm (.of_forall fun s => ?_)
  have hy' : 1 ≤ y := by linarith
  have hb : 2 ≤ bandwidth y :=
    le_trans (le_trans (by linarith) (add_one_le_exp _)) (bandwidth_ge hy')
  have hl : 0 ≤ log (bandwidth y) := log_nonneg (by linarith)
  have hp : 0 < y := by positivity
  let f := fun z => levelCut m y H z - depthCut m y a H z
  have aux (z) (hz : f z ≠ 0) :
      |z.im| ≤ bandwidth y ∧ ‖f z‖ ≤ exp 3 / y^3 * weight m 1 z := by
    unfold f levelCut depthCut at hz ⊢
    split_ifs at hz ⊢ with hz₁ hz₂ hz₃
    · simp at hz
    · rw [sub_zero] at hz ⊢
      have hm : m z ≠ 0 := fun he => hz (slice_zero he y)
      exact ⟨hz₁, drop hy' (not_le.mp (fun e => hz₂ ⟨e,h.left z hm,hz₁⟩)).le⟩
    · exact (hz₁ hz₃.2.2).elim
    · simp at hz
  classical
  let t := s.filter (fun z => f z ≠ 0)
  calc
    _ = ‖∑ z ∈ t, f z‖ := by
      rw [Finset.sum_subset (Finset.filter_subset _ _)
        (fun z hz hz' => by_contra fun e => hz' (Finset.mem_filter.mpr ⟨hz, e⟩))]
    _ ≤ exp 3 / y^3 * ∑ z ∈ t, weight m 1 z := by
      rw [Finset.mul_sum]
      exact (norm_sum_le ..).trans (Finset.sum_le_sum
        (fun z hz => (aux z (Finset.mem_filter.mp hz).2).2))
    _ ≤ exp 3 / y^3 * (C * (log (bandwidth y))^2) := by
      gcongr
      exact k _ hb _ (fun z hz => (aux z (Finset.mem_filter.mp hz).2).1)
    _ ≤ exp 3 / y^3 * (C * (4*y)^2) := by
      gcongr
      exact log_bandwidth hy'
    _ = _ := by field_simp

omit h in
theorem price_band {H y : ℝ} (hy : 2 ≤ y) (hb : bandwidth y ≤ H) :
    (log H + 1)^2 / H ≤ 48 / y := by
  have e := (bandwidth_ge (y := y) (by linarith)).trans hb
  have hp := (exp_pos _).trans_le e
  have hl := (le_log_iff_exp_le hp).mpr e
  rw [div_le_div_iff₀ hp (by positivity)]
  have k := pow_div_factorial_le_exp (log H) (by linarith) 3
  rw [exp_log hp] at k
  norm_num [Nat.factorial] at k
  calc
    _ ≤ (2 * log H)^2 * (2 * log H) := by
      have : 0 ≤ log H := by linarith
      gcongr <;> linarith
    _ ≤ _ := by linarith

/-- Spectral side of the sharp-cutoff formula, retaining all depths. -/
theorem spectral {F : ℝ → ℝ} (hf : Render h F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in atTop, ∀ H : ℝ, bandwidth y ≤ H →
      ∃ W, HasSum (levelCut m y H) W ∧
        ‖(probe F y H : ℂ) - W‖ ≤ C * ((log H + 1)^δ / H) := by
  obtain ⟨C, hC, c⟩ := replacing h
  obtain ⟨u, hu⟩ := eventually_atTop.1 total_eventual
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop 2, bandwidth_tendsto.eventually (eventually_ge_atTop 2),
    bandwidth_tendsto.eventually (eventually_ge_atTop u)]
    with y hy hb hb' H hH
  specialize c H y (hb.trans hH) (hu _ (hb'.trans hH)) hy
  have r := probe_series h hf (y := y) (by linarith) H
  have q : Summable (levelCut m y H) := by
    have r' := r.summable.sub (summable_of_sum_le (fun _ => norm_nonneg _) c).of_norm
    simpa only [sub_sub_cancel] using r'
  refine ⟨_,q.hasSum,le_of_tendsto (r.sub q.hasSum).norm (.of_forall (fun s => ?_))⟩
  exact (norm_sum_le ..).trans (c s)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Window.Sine
