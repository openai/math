module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferFilterAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferOps
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Proof of filtering and realization theory

The building block is a single compactly supported convolution,
contracted by a factor `t` from the desired widths. Use a dyadic family
of these, extrapolating to zero with uniformly bounded total weight
and reproducing polynomials at zero.

For rate enforcement, the key is that the crude logarithmic cost
is invisible to each derivative price separately.
For preservation of symbolic profiles, we only need pointwise estimates:
estimate the error along lines in the convolution, *before* averaging,
using polynomial reproduction and approximation of symbolic arcs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

noncomputable section

section
namespace FilterProof

open RawFilter MeasureTheory
open scoped ContDiff

section Richardson

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
variable (n : ℕ) (t : ℝ)

lemma rich_const (y : S) : rich n (fun _ => y) t = y := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => rw [rich, ih, ih, sub_self, smul_zero, add_zero]

lemma rich_add (f g : ℝ → S) :
    rich n (fun t => f t + g t) t = rich n f t + rich n g t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    simp only [rich, ih, add_sub_add_comm, smul_add]
    abel

lemma rich_sub (f g : ℝ → S) :
    rich n (fun t => f t - g t) t = rich n f t - rich n g t := by
  rw [eq_sub_iff_add_eq, ← rich_add]
  simp only [sub_add_cancel]

variable {t}

lemma rich_map {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R] (L : R →ₗ[ℝ] S)
    {f : ℝ → R} {g : ℝ → S} (h : ∀ t ∈ Set.Icc 0 1, g t = L (f t)) (ht : t ∈ Set.Icc 0 1) :
    rich n g t = L (rich n f t) := by
  induction n generalizing t with
  | zero => exact h _ ht
  | succ n ih =>
    rw [rich, rich, ih ht, ih ⟨div_nonneg ht.1 zero_le_two, (half_le_self ht.1).trans ht.2⟩,
      map_add, map_smul, map_sub]

-- The worst-case norm loss stays uniformly bounded in depth.

lemma rich_budget (n : ℕ) : ∀ {t : ℝ} {f : ℝ → S} {M : ℝ},
    (∀ i ≤ n, ‖f (t / 2^i)‖ ≤ M) → ‖rich n f t‖ ≤ Real.exp (4 - 4 / 2^n) * M := by
  induction n with
  | zero => intro _ _ _ h; simpa [rich] using h 0 le_rfl
  | succ n ih =>
    intro t f M h
    have h₁ : ‖rich n f t‖ ≤ _ := ih fun i hi => h i (Nat.le_succ_of_le hi)
    have h₂ : ‖rich n f (t/2)‖ ≤ _ := ih fun i hi => by
      rw [div_div, ← pow_succ']
      exact h (i + 1) (by omega)
    rw [rich, pow_succ]
    apply (norm_add_le _ _).trans
    have hn : (1 : ℝ) ≤ 2^n := one_le_pow₀ one_le_two
    have hp : (0 : ℝ) < 2^n * 2 - 1 := by linarith only [hn]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)]
    apply (add_le_add h₂ (mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add h₂ h₁)) (by positivity))).trans
    rw [← two_mul, ← mul_assoc, ← one_add_mul]
    rw [show 4 - 4 / ((2 : ℝ)^n * 2) = 2 / 2^n + (4 - 4 / 2^n) by ring, Real.exp_add, mul_assoc]
    refine mul_le_mul_of_nonneg_right (LE.le.trans ?_ (Real.add_one_le_exp _))
      ((norm_nonneg _).trans h₂)
    rw [add_comm, mul_comm, ← div_eq_mul_inv]
    gcongr
    linarith only [hn]

lemma rich_bound {f : ℝ → S} {M : ℝ} (h : ∀ i ≤ n, ‖f (t / 2^i)‖ ≤ M) :
    ‖rich n f t‖ ≤ Real.exp 4 * M :=
  (rich_budget n h).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp_of_le (sub_le_self _ (by positivity)))
    ((norm_nonneg _).trans (h 0 (Nat.zero_le _))))

lemma rich_monomial (y : S) (k : ℕ) (hk : k ≤ n) (t : ℝ) :
    rich n (fun t => t^k • y) t = (0 : ℝ)^k • y := by
  let f := fun t : ℝ => t^k • y
  have h (m : ℕ) (t : ℝ) : (2 : ℝ)^k • rich m f (t/2) = rich m f t := by
    induction m generalizing t with
    | zero => simp [rich, f, smul_smul, ← mul_pow, mul_div_cancel₀]
    | succ m ih => rw [rich, rich, smul_add, smul_comm _ _ (_ - _), smul_sub, ih, ih]
  induction n generalizing t with
  | zero =>
    have : k=0 := by omega
    simp [this, rich]
  | succ n ih =>
    rw [rich]
    rcases hk.eq_or_lt with he | he
    · have hp : 0 < k := by omega
      have hk : (2 : ℝ)^k - 1 ≠ 0 := sub_ne_zero.mpr
        (one_lt_pow₀ one_lt_two hp.ne').ne'
      have eq (z : S) : z - (2 : ℝ)^k • z = -(2^k - (1 : ℝ)) • z := by
        rw [neg_sub, sub_smul, one_smul]
      rw [← he, ← h n t, eq, smul_smul,
        mul_neg, inv_mul_cancel₀ hk, neg_smul, one_smul, add_neg_cancel,
        zero_pow hp.ne', zero_smul]
    rw [ih (by omega), ih (by omega), sub_self, smul_zero, add_zero]

lemma rich_poly (m : ℕ) (h : m ≤ n + 1) (y : ℕ → S) (t : ℝ) :
    rich n (fun t => ∑ k ∈ Finset.range m, t^k • y k) t =
      ∑ k ∈ Finset.range m, (0 : ℝ)^k • y k := by
  induction m with
  | zero => simp [rich_const]
  | succ m ih =>
    simp only [Finset.sum_range_succ]
    rw [rich_add, ih (by omega), rich_monomial _ _ _ (by omega)]

lemma rich_error {f : ℝ → S} {M : ℝ} (m : ℕ) (h : m ≤ n + 1) (y : ℕ → S)
    (herr : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t - ∑ k ∈ Finset.range m, t^k • y k‖ ≤ M) :
    ‖rich n f 1 - f 0‖ ≤ (Real.exp 4 + 1) * M := by
  rw [add_one_mul]
  apply (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
  refine add_le_add ?_ ((norm_sub_rev ..).trans_le (herr 0 ⟨le_rfl, zero_le_one⟩))
  rw [← rich_poly n m h y 1, ← rich_sub]
  exact rich_bound n fun i _ => herr _ ⟨by positivity,
    div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity)⟩

end Richardson

variable {ι S : Type} [Fintype ι] [NormedAddCommGroup S] [NormedSpace ℝ S]
variable {u : ι → ℝ}

section kernel

lemma bell_smooth : ContDiff ℝ ∞ (bell ι) :=
  expNegInvGlue.contDiff.comp (by fun_prop)

lemma bell_stays (h : bell ι u ≠ 0) : ∑ i, u i ^ 2 ≤ 1 := by
  by_contra! he
  exact h (expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr he.le))

lemma norm_le (h : ∑ i, u i ^ 2 ≤ 1) : ‖u‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have : u i ^ 2 ≤ 1 :=
    le_trans (Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)) h
  rwa [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]

lemma bell_compact : HasCompactSupport (bell ι) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) fun _ hu =>
    mem_closedBall_zero_iff.mpr (norm_le (bell_stays hu))

lemma bell_mass : 0 < ∫ v, bell ι v := by
  apply integral_pos_of_integrable_nonneg_nonzero bell_smooth.continuous
    (bell_smooth.continuous.integrable_of_hasCompactSupport bell_compact)
    (fun _ => expNegInvGlue.nonneg _) (x := 0)
  simp [bell]

lemma smooth : ContDiff ℝ ∞ (kernel ι) :=
  contDiff_const.mul bell_smooth

lemma stays (h : kernel ι u ≠ 0) : ∑ i, u i ^ 2 ≤ 1 :=
  bell_stays (right_ne_zero_of_mul h)

lemma inside : tsupport (kernel ι) ⊆ Metric.closedBall 0 1 :=
  closure_minimal (fun _ hu => mem_closedBall_zero_iff.mpr (norm_le (stays hu)))
    Metric.isClosed_closedBall

lemma compact : HasCompactSupport (kernel ι) :=
  bell_compact.mul_left

lemma mass : ∫ v, kernel ι v = 1 := by
  unfold kernel
  rw [integral_const_mul, inv_mul_cancel₀ bell_mass.ne']

lemma pos (u : ι → ℝ) : 0 ≤ kernel ι u :=
  mul_nonneg (inv_pos.mpr bell_mass).le (expNegInvGlue.nonneg _)

-- Average over unit ball

def avg (f : (ι → ℝ) → S) := ∫ u, kernel ι u • f u

lemma avg_int {f : (ι → ℝ) → S} (hf : Continuous f) :
    Integrable (fun u => kernel ι u • f u) :=
  (smooth.continuous.smul hf).integrable_of_hasCompactSupport compact.smul_right

lemma avg_congr {f g : (ι → ℝ) → S} (h : ∀ u, ∑ i, u i ^ 2 ≤ 1 → f u = g u) :
    avg f = avg g := by
  apply integral_congr_ae
  filter_upwards with u
  by_cases hz : kernel ι u = 0
  · simp [hz]
  rw [h _ (stays hz)]

lemma avg_add {f g : (ι → ℝ) → S} (hf : Continuous f) (hg : Continuous g) :
    avg (fun u => f u + g u) = avg f + avg g := by
  simp only [avg, smul_add]
  exact integral_add (avg_int hf) (avg_int hg)

lemma avg_sub {f g : (ι → ℝ) → S} (hf : Continuous f) (hg : Continuous g) :
    avg (fun u => f u - g u) = avg f - avg g := by
  simp only [avg, smul_sub]
  exact integral_sub (avg_int hf) (avg_int hg)

lemma avg_smul (f : (ι → ℝ) → S) (c : ℝ) :
    avg (fun u => c • f u) = c • avg f := by
  simp only [avg, smul_comm _ c, integral_smul]

lemma avg_const [CompleteSpace S] (y : S) : avg (fun _ : ι → ℝ => y) = y := by
  rw [avg, integral_smul_const, mass, one_smul]

lemma avg_bound {f : (ι → ℝ) → S} {M : ℝ} (h : ∀ u, ‖u‖ ≤ 1 → ‖f u‖ ≤ M) :
    ‖avg f‖ ≤ M := by
  apply (norm_integral_le_of_norm_le (avg_int (continuous_const (y := M))) ?_).trans
    (avg_const M).le
  filter_upwards with u
  by_cases hz : kernel ι u = 0
  · simp [hz]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pos _)]
  exact mul_le_mul_of_nonneg_left (h _ (norm_le (stays hz))) (pos u)

lemma avg_rotate (Q : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ))
    (hQ : ∀ u : ι → ℝ, ∑ i, Q u i ^ 2 = ∑ i, u i ^ 2)
    (f : (ι → ℝ) → S) : avg (fun u => f (Q u)) = avg f := by
  have rad (u) : kernel ι (Q u) = kernel ι u := by simp [kernel, bell, hQ]
  have hQ' : LinearMap.det Q.toLinearMap ≠ 0 := Q.isUnit_det'.ne_zero
  have hm : MeasurableEmbedding Q :=
    Q.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  obtain ⟨c, hc⟩ : ∃ c : ENNReal, Measure.map Q volume = c • volume :=
    ⟨_, Real.map_linearMap_volume_pi_eq_smul_volume_pi hQ'⟩
  have hc' := hm.integral_map (μ := volume) (kernel ι)
  rw [hc, integral_smul_measure, mass, smul_eq_mul, mul_one] at hc'
  simp only [rad, mass] at hc'
  have he := hm.integral_map (μ := volume) (fun u => kernel ι u • f u)
  rw [hc, integral_smul_measure, hc', one_smul] at he
  simp only [rad] at he
  exact he.symm

lemma avg_odd (f : (ι → ℝ) → S) (h : ∀ u, f (-u) = -f u) : avg f = 0 := by
  have he := avg_rotate (LinearEquiv.neg ℝ) (by simp) f
  simp only [LinearEquiv.neg_apply, h, avg, smul_neg, integral_neg] at he
  have : (2 : ℝ) • avg f = 0 := by rw [two_smul]; exact neg_eq_iff_add_eq_zero.mp he
  exact (smul_eq_zero.mp this).resolve_left two_ne_zero

end kernel

section Properties

variable {σ : ι → ℝ} {g h : (ι → ℝ) → S} {x : ι → ℝ}

def smoothAt (g : (ι → ℝ) → S) (σ x : ι → ℝ) (t : ℝ) :=
  avg (fun u => g (x + t • (σ * u)))

lemma formula (T : ℝ) : filterRaw T σ g x = rich (depth T) (smoothAt g σ x) 1 := rfl

lemma scale_mem {t : ℝ} (ht : t ∈ Set.Icc 0 1) {u : ι → ℝ} (hu : ‖u‖ ≤ 1) : ‖t • u‖ ≤ 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hu

theorem local_eq (T : ℝ) (he : ∀ u, ‖u‖ ≤ 1 → g (x + σ * u) = h (x + σ * u)) :
    filterRaw T σ g x = filterRaw T σ h x := by
  rw [formula, formula]
  refine rich_map _ LinearMap.id (f := smoothAt h σ x) (fun t ht => ?_) ⟨zero_le_one, le_rfl⟩
  exact avg_congr fun u hu => by
    rw [← mul_smul_comm]
    exact he _ (scale_mem ht (norm_le hu))

lemma zero (T : ℝ) : filterRaw T σ (0 : (ι → ℝ) → S) x = 0 := by
  simp [filterRaw, rich_const]

theorem compact_out (T : ℝ) (σ : ι → ℝ) (hg : HasCompactSupport g) :
    HasCompactSupport (filterRaw T σ g) := by
  apply HasCompactSupport.of_support_subset_isCompact ((hg.isCompact.prod
    (isCompact_closedBall 0 1)).image (f := fun p => p.1 - σ * p.2) (by fun_prop))
  intro x hx
  by_contra he
  refine hx ((local_eq T ?_).trans (zero T))
  intro u hu
  by_contra hne
  exact he ⟨(_, u), ⟨subset_tsupport _ hne, mem_closedBall_zero_iff.mpr hu⟩,
    add_sub_cancel_right _ _⟩

theorem add (T : ℝ) (σ : ι → ℝ) (hg : Continuous g) (hh : Continuous h) :
    filterRaw T σ (fun x => g x + h x) = fun x => filterRaw T σ g x + filterRaw T σ h x := by
  funext x
  rw [formula, formula, formula, ← rich_add]
  congr 2
  funext t
  exact avg_add (by fun_prop) (by fun_prop)

variable [FiniteDimensional ℝ S]

theorem affine (T : ℝ) (σ : ι → ℝ) (L : (ι → ℝ) →ₗ[ℝ] S) (y : S) :
    filterRaw T σ (fun x => y + L x) = fun x => y + L x := by
  funext x
  have : CompleteSpace S := FiniteDimensional.complete ℝ _
  have hs : smoothAt (fun x => y + L x) σ x = fun _ => y + L x := by
    funext t
    simp only [smoothAt, map_add, ← add_assoc]
    rw [avg_add continuous_const (L.continuous_of_finiteDimensional.comp' (by fun_prop)),
      avg_const, avg_odd _ (by simp), add_zero]
  rw [formula, hs, rich_const]

theorem covariant {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]
    (T : ℝ) (Q : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (L : R →ₗ[ℝ] S)
    {g : (ι → ℝ) → R} {τ y : ι → ℝ}
    (hQ : ∀ u : ι → ℝ, ∑ i, Q u i ^ 2 = ∑ i, u i ^ 2) (hg : Continuous g)
    (he : ∀ u : ι → ℝ, ∑ i, u i ^ 2 ≤ 1 → h (y + τ * Q u) = L (g (x + σ * u))) :
    filterRaw T τ h y = L (filterRaw T σ g x) := by
  have : CompleteSpace R := FiniteDimensional.complete ℝ _
  have : CompleteSpace S := FiniteDimensional.complete ℝ _
  rw [formula, formula]
  refine rich_map _ L (fun t ht => ?_) ⟨zero_le_one, le_rfl⟩
  have e (f : (ι → ℝ) → R) (hf : Continuous f) :
      avg (fun u => L (f u)) = L (avg f) := by
    let l := L.toContinuousLinearMap
    change ∫ u, kernel ι u • l (f u) = l (∫ u, kernel ι u • f u)
    rw [← l.integral_comp_comm (avg_int hf)]
    simp only [map_smul]
  unfold smoothAt
  rw [← avg_rotate Q hQ, ← e _ (by fun_prop)]
  refine avg_congr fun u hu => ?_
  rw [← mul_smul_comm, ← mul_smul_comm, ← map_smul]
  apply he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ ht.1 ht.2)).trans hu

end Properties

-- Rich commutes with averaging, allowing pathwise error bounds.

lemma avg_rich (f : (ι → ℝ) → ℝ → S) (hf : ∀ t, Continuous fun u => f u t) (n : ℕ) (t : ℝ) :
    Continuous (fun u => rich n (f u) t) ∧
      avg (fun u => rich n (f u) t) = rich n (fun t => avg (fun u => f u t)) t := by
  induction n generalizing t with
  | zero => exact ⟨hf _, rfl⟩
  | succ n ih =>
    obtain ⟨hc, he⟩ := ih t
    obtain ⟨hc', he'⟩ := ih (t/2)
    simp only [rich]
    refine ⟨hc'.add (continuous_const.smul (hc'.sub hc)), ?_⟩
    rw [avg_add hc', avg_smul, avg_sub hc' hc, he, he']
    exact continuous_const.smul (hc'.sub hc)

theorem error [FiniteDimensional ℝ S] {T M : ℝ} {σ x : ι → ℝ} {g : (ι → ℝ) → S}
    (hg : Continuous g)
    (he : ∀ u, ‖u‖ ≤ 1 → ‖rich (depth T) (fun t => g (x + t • (σ * u))) 1 - g x‖ ≤ M) :
    ‖filterRaw T σ g x - g x‖ ≤ M := by
  have : CompleteSpace S := FiniteDimensional.complete ℝ _
  obtain ⟨hc, ha⟩ := avg_rich (fun u t => g (x + t • (σ * u))) (fun _ => by fun_prop) (depth T) 1
  have hb := avg_bound he
  rw [avg_sub hc continuous_const, avg_const, ha] at hb
  exact hb

section Convolution

open scoped Convolution

-- Transfer differentiations to the kernel, staying supported in the unit ball.

lemma conv_bound (n : ℕ) {A B : Type}
    [NormedAddCommGroup A] [NormedAddCommGroup B] [NormedSpace ℝ A] [NormedSpace ℝ B]
    (L : A →L[ℝ] S →L[ℝ] B) {φ : (ι → ℝ) → A} (hφ : ContDiff ℝ ∞ φ)
    (hs : tsupport φ ⊆ Metric.closedBall 0 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : (ι → ℝ) → S) (x : ι → ℝ) (M : ℝ),
      Continuous g → (∀ u, ‖u‖ ≤ 1 → ‖g (x - u)‖ ≤ M) →
      ‖iteratedFDeriv ℝ n (φ ⋆[L] g) x‖ ≤ C * M := by
  have hc : HasCompactSupport φ :=
    (isCompact_closedBall 0 1).of_isClosed_subset (isClosed_tsupport _) hs
  induction n generalizing A B with
  | zero =>
    refine ⟨‖L‖ * (∫ u, ‖φ u‖) + 1, by positivity, fun g x M _ he => ?_⟩
    have hi := ((hφ.continuous.integrable_of_hasCompactSupport hc
      (μ := volume)).norm.const_mul ‖L‖).mul_const M
    rw [norm_iteratedFDeriv_zero]
    refine (norm_integral_le_of_norm_le hi ?_).trans ?_
    · filter_upwards with u
      by_cases hz : φ u = 0
      · simp [hz]
      exact (L.le_opNorm₂ ..).trans (mul_le_mul_of_nonneg_left
        (he _ (mem_closedBall_zero_iff.mp (hs (subset_tsupport _ hz)))) (by positivity))
    · rw [integral_mul_const, integral_const_mul, add_one_mul]
      exact le_add_of_nonneg_right ((norm_nonneg _).trans (he 0 (by simp)))
  | succ n ih =>
    obtain ⟨C, hC, h⟩ := ih (L.precompL _) (hφ.fderiv_right (by simp))
      ((tsupport_fderiv_subset ℝ).trans hs) (hc.fderiv ℝ)
    refine ⟨C, hC, fun g x M hg he => ?_⟩
    have hd : fderiv ℝ (φ ⋆[L] g) = fderiv ℝ φ ⋆[L.precompL _] g :=
      funext fun y => (hc.hasFDerivAt_convolution_left L (hφ.of_le (by simp))
        hg.locallyIntegrable y).fderiv
    rw [← norm_iteratedFDeriv_fderiv, hd]
    exact h g x M hg he

def expand (σ : ι → ℝ) (t : ℝ) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => (-t⁻¹) • (x / σ)
    map_add' := by intros; ext; simp [add_div, mul_add]
    map_smul' := by intros; ext; simp; ring }

def contract (σ : ι → ℝ) (t : ℝ) (x : ι → ℝ) := (-t) • (σ * x)

variable {t : ℝ} {σ x : ι → ℝ} {g : (ι → ℝ) → S}

lemma match_scale (hσ : ∀ i, 0 < σ i) (ht : 0 < t) (u : ι → ℝ) :
    contract σ t (expand σ t x - u) = x + t • (σ * u) := by
  ext i
  change -t * (σ i * (-t⁻¹ * (x i / σ i) - u i)) = x i + _
  simp
  field_simp [(hσ i).ne']
  ring

def base (f : (ι → ℝ) → S) := (kernel ι ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f)

lemma base_smooth (hg : Continuous g) : ContDiff ℝ ∞ (base g) :=
  (compact (ι := ι)).contDiff_convolution_left (f := kernel ι) _ smooth hg.locallyIntegrable

lemma via_scale (hσ : ∀ i, 0 < σ i) (ht : 0 < t) :
    (fun x => smoothAt g σ x t) = (base (g ∘ contract σ t)) ∘ expand σ t := by
  funext x
  unfold base smoothAt
  change _ = avg (fun u => g (contract σ t (expand σ t x - u)))
  simp only [match_scale hσ ht]

lemma scale_smooth (hσ : ∀ i, 0 < σ i) (ht : 0 < t) (hg : Continuous g) :
    ContDiff ℝ ∞ (fun x => smoothAt g σ x t) := by
  rw [via_scale hσ ht]
  exact (base_smooth (hg.comp (by unfold contract; fun_prop))).comp (expand σ t).contDiff

lemma scale_bound (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (g : (ι → ℝ) → S) (σ x : ι → ℝ) (M t : ℝ),
      (∀ i, 0 < σ i) → 0 < t → t ≤ 1 → Continuous g →
      (∀ u, ‖u‖ ≤ 1 → ‖g (x + σ * u)‖ ≤ M) →
      ∀ v : Fin n → ι → ℝ,
        ‖iteratedFDeriv ℝ n (fun x => smoothAt g σ x t) x v‖ ≤
          C * M * t⁻¹^n * ∏ j, ‖v j / σ‖ := by
  obtain ⟨C, hC, h⟩ := conv_bound (ι := ι) (S := S) n
    (ContinuousLinearMap.lsmul ℝ ℝ) smooth inside
  refine ⟨C, hC, fun g σ x M t hσ ht ht' hg he v => ?_⟩
  have hf : Continuous (g ∘ contract σ t) := hg.comp (by unfold contract; fun_prop)
  have hb : ‖iteratedFDeriv ℝ n (base (g ∘ contract σ t)) (expand σ t x)‖ ≤ C * M := by
    apply h _ _ _ hf
    intro u hu
    rw [Function.comp_apply, match_scale hσ ht, ← mul_smul_comm]
    exact he _ (scale_mem ⟨ht.le, ht'⟩ hu)
  rw [via_scale hσ ht, (expand σ t).iteratedFDeriv_comp_right (base_smooth hf) _
    (WithTop.coe_le_coe.mpr le_top),
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  apply (ContinuousMultilinearMap.le_opNorm ..).trans
  apply (mul_le_mul_of_nonneg_right hb (by positivity)).trans
  change C * M * ∏ i, ‖(-t⁻¹) • (v i / σ)‖ ≤ _
  simp [norm_smul, abs_of_pos ht, Finset.prod_mul_distrib, mul_assoc]

end Convolution

lemma rich_iter (f : (ι → ℝ) → ℝ → S)
    (hf : ∀ t, 0 < t → ContDiff ℝ ∞ (fun x => f x t)) (m : ℕ) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (fun x => rich m (f x) t) ∧
    ∀ (x : ι → ℝ) (n : ℕ) (v : Fin n → ι → ℝ),
      iteratedFDeriv ℝ n (fun x => rich m (f x) t) x v =
        rich m (fun t => iteratedFDeriv ℝ n (fun x => f x t) x v) t := by
  induction m generalizing t with
  | zero => exact ⟨hf t ht, fun _ _ _ => rfl⟩
  | succ m ih =>
    obtain ⟨h, e⟩ := ih ht
    obtain ⟨h', e'⟩ := ih (half_pos ht)
    simp only [rich]
    refine ⟨h'.add ((h'.sub h).const_smul _), fun x n v => ?_⟩
    let g := fun t x => rich m (f x) t
    have hn : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    have h₁ : ContDiffAt ℝ n (g (t/2)) x := (h'.of_le hn).contDiffAt
    have h₂ : ContDiffAt ℝ n (g t) x := (h.of_le hn).contDiffAt
    change iteratedFDeriv ℝ n (g (t/2) + ((2 : ℝ)^(m + 1) - 1)⁻¹ • (g (t/2) - g t)) x v = _
    rw [iteratedFDeriv_add_apply h₁, iteratedFDeriv_const_smul_apply,
      iteratedFDeriv_sub_apply h₁ h₂, ← e, ← e']
    · rfl
    · exact h₁.sub h₂
    · exact (h₁.sub h₂).const_smul _

theorem smooth_out (T : ℝ) {σ : ι → ℝ} {g : (ι → ℝ) → S}
    (hσ : ∀ i, 0 < σ i) (hg : Continuous g) :
    ContDiff ℝ ∞ (filterRaw T σ g) :=
  (rich_iter (smoothAt g σ) (fun _ ht => scale_smooth hσ ht hg) (depth T) zero_lt_one).1

lemma slack_one (T : ℝ) : 1 ≤ slack T :=
  le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right (le_max_right ..)))

lemma depth_ok (T : ℝ) : (2 : ℝ) ^ depth T ≤ slack T := by
  apply le_trans _ (Nat.floor_le (zero_le_one.trans (slack_one T)))
  have hp := Nat.floor_pos.mpr (slack_one T)
  exact_mod_cast Nat.pow_log_le_self 2 hp.ne'

theorem bound (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T : ℝ) {σ : ι → ℝ} {g : (ι → ℝ) → S} {x : ι → ℝ} {M : ℝ},
      (∀ i, 0 < σ i) → Continuous g → (∀ u : ι → ℝ, ‖u‖ ≤ 1 → ‖g (x + σ * u)‖ ≤ M) →
      ∀ v : Fin n → ι → ℝ,
      ‖iteratedFDeriv ℝ n (filterRaw T σ g) x v‖ ≤
        C * M * slack T ^ n * ∏ j, ‖v j / σ‖ := by
  obtain ⟨C, hC, h⟩ := scale_bound (ι := ι) (S := S) n
  refine ⟨Real.exp 4 * C, by positivity, fun T σ g x M hσ hg he v => ?_⟩
  have hM : 0 ≤ M := (norm_nonneg _).trans (he 0 (by simp))
  rw [show filterRaw T σ g = _ from funext (fun _ => formula T),
    (rich_iter (smoothAt g σ) (fun _ ht => scale_smooth hσ ht hg) _ zero_lt_one).2,
    mul_assoc (Real.exp _), mul_assoc (Real.exp _), mul_assoc (Real.exp _)]
  apply rich_bound
  intro i hi
  apply (h _ _ _ _ _ hσ (by positivity)
    (div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity)) hg he v).trans
  rw [one_div, inv_inv]
  gcongr
  exact (pow_le_pow_right₀ one_le_two hi).trans (depth_ok T)

end FilterProof
end

section
namespace FilterProof

open Ultra RawFilter RawRender
open scoped ContDiff

variable {R S ι : Type} [Fintype ι]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedAddCommGroup S] [NormedSpace ℝ S]

section Rates

theorem slack_thin [Zoom] {T : Hy ℝ} (h : Moderate T) : slack T ≲[thin] 1 := by
  obtain ⟨t, ht⟩ := h.exists_value
  have hp : (0:K) < 1 + max t 0 := add_pos_of_pos_of_nonneg zero_lt_one (le_max_right ..)
  have he := (Reads.one.add (ht.max .zero)).log hp.ne'
  simpa only [slack, stepR_zero] using
    (Reads.one.add he).price_iff.mp (.add .one (.log _))

variable {T : Hy ℝ} {σ x : Hy (ι → ℝ)} {g : Hy ((ι → ℝ) → S)}

theorem cd (hσ : Ev (∀ i, 0 < σ i)) (hg : Ev (Continuous g)) (n : ℕ) :
    Ev (ContDiff ℝ n (filterRaw T σ g)) := by
  filter_upwards [hσ, hg] with _ hs hg
  exact (smooth_out T hs hg).of_le (WithTop.coe_le_coe.mpr le_top)

theorem gross {b : Budget} {y : Hy ℝ} (n : ℕ)
    (hT : slack T ≲[b] 1) (hσ : Ev (∀ i, 0 < σ i)) (hg : Ev (Continuous g))
    (h : ∀ u : Hy (ι → ℝ), Ev (‖u‖ ≤ 1) → ‖g (x + σ * u)‖ ≲[b] y)
    (v : Hy (Fin n → ι → ℝ)) (hv : ∀ j i, v j i ≲[b] σ i) :
    ‖iteratedFDeriv ℝ n (filterRaw T σ g) x v‖ ≲[b] y := by
  have hv' (j) : ‖v j / σ‖ ≲[b] 1 := by
    apply bound_pi_iff.mpr
    intro i
    simp only [Pi.div_apply, div_eq_mul_inv]
    refine ((hv j i).mul .rfl).trans (.of_ev_eq (hσ.mono fun hs => mul_inv_cancel₀ (hs i).ne'))
  have hp : (∏ j, ‖v j / σ‖) ≲[b] 1 := by
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact .rfl
    | insert j s hj ih => simp only [Finset.prod_insert hj]; exact (hv' j).mul_left ih
  obtain ⟨c, hc, _, he⟩ := b.uniform (fun u => ‖u‖ ≤ 1) (fun u => ‖g (x + σ * u)‖) (fun _ => y) h
  obtain ⟨C, _, hh⟩ := bound (ι := ι) (S := S) n
  have hu : C * (c * |y|) ≲[b] y :=
    (Budget.Bound.const C).mul_left ((b.bound_one.mpr hc).mul_left (.abs .rfl))
  have ht : slack T ^ n ≲[b] 1 := by simpa only [one_pow] using hT.pow n
  refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) ((hu.mul_right ht).mul_right hp)
  filter_upwards [he, hσ, hg] with _ he hs hg
  exact hh T hs hg (fun u hu => (le_abs_self _).trans (he u hu)) v

variable [Zoom]

theorem box_rate {U : Set (ι → K)} {r : ι → ℝ} {p : ℝ}
    (hT : Moderate T) (hσ : Ev (∀ i, 0 < σ i)) (hg : Ev (Continuous g))
    (hlo : ∀ i, stepR (r i) ≲[thin] σ i)
    (h : ∀ ⦃a⦄, a ∈ U → ∀ ⦃x : Hy (ι → ℝ)⦄, Reads a x →
      ∀ u : Hy (ι → ℝ), Ev (‖u‖ ≤ 1) → ‖g (x + σ * u)‖ ≲[thin] stepR p) :
    BoxRateZ (filterRaw T σ g) U p r :=
  fun _ ha _ hx n => ⟨(cd hσ hg n).mono fun h => h.contDiffAt,
    fun v hv => gross n (slack_thin hT) hσ hg (h ha hx) v fun j i => (hv j i).trans (hlo i)⟩

theorem tame_point (hT : Moderate T) (hσ : Ev (∀ i, 0 < σ i)) (hg : Ev (Continuous g))
    (hlo : ∀ i, ¬Flat (σ i))
    (h : ∀ u : Hy (ι → ℝ), Ev (‖u‖ ≤ 1) → Moderate ‖g (x + σ * u)‖) (n : ℕ) :
    Moderate ‖iteratedFDeriv ℝ n (filterRaw T σ g) x‖ := by
  refine TransferProof.multilinear_unit_iff.mpr fun v hv =>
    gross n ((slack_thin hT).mono thin_le_wide) hσ hg h v fun j i =>
      (bound_pi_iff.mp (hv j) i).trans (of_not_flat (hlo i))

theorem tame {U : Set (ι → K)}
    (hT : Moderate T) (hσ : Ev (∀ i, 0 < σ i)) (hg : Ev (Continuous g))
    (hlo : ∀ i, ¬Flat (σ i))
    (h : ∀ ⦃a⦄, a ∈ U → ∀ ⦃x : Hy (ι → ℝ)⦄, Reads a x →
      ∀ u : Hy (ι → ℝ), Ev (‖u‖ ≤ 1) → Moderate ‖g (x + σ * u)‖) :
    TameZ (filterRaw T σ g) U :=
  fun _ ha _ hx n => ⟨(cd hσ hg n).mono fun h => h.contDiffAt,
    tame_point hT hσ hg hlo (h ha hx) n⟩

end Rates

section Paths

theorem deep {T : Hy ℝ} (hT : ∀ c : ℝ, Ev (c < T)) (m : ℕ) :
    Ev (m ≤ depth T) := by
  filter_upwards [hT (Real.exp (2^m))] with _ h
  apply Nat.le_log_of_pow_le (by norm_num)
  apply Nat.le_floor
  rw [Nat.cast_pow, Nat.cast_ofNat]
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  rw [← Real.exp_le_exp, Real.exp_log (add_pos_of_pos_of_nonneg zero_lt_one (le_max_right ..))]
  exact (h.le.trans (le_max_left ..)).trans (le_add_of_nonneg_left zero_le_one)

variable [Zoom]

variable {A B : Type}
  [Arcs A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B S] [RepsCart B S]
  {f : A → B} {U : Set A}
  {T : Hy ℝ} {σ x : Hy (ι → ℝ)} {g : Hy ((ι → ℝ) → S)}

-- A unit-size path in real coordinates travels *less* than the
-- symbolic domain allows; the gap in price can depend on the path.

def Travels (f : A → B) (U : Set A) (path : Hy (ℝ → S)) :=
  ∃ (w : K → A) (q : ℝ), Arc w ∧ Set.MapsTo w delta U ∧ 0 < q ∧
    ∀ {a : K}, Price 0 a → ∀ {t : Hy ℝ}, Reads a t →
      Reads (f (w (mon q * a))) (path t)

def Routes (f : A → B) (U : Set A) (g : Hy ((ι → ℝ) → S)) (σ x : Hy (ι → ℝ)) :=
  ∀ u : Hy (ι → ℝ), Ev (‖u‖ ≤ 1) → Travels f U (fun t => g (x + t • (σ * u)))

theorem Routes.moderate (h : Routes f U g σ x) (u : Hy (ι → ℝ)) (hu : Ev (‖u‖ ≤ 1)) :
    Moderate ‖g (x + σ * u)‖ := by
  obtain ⟨_, _, _, _, _, hr⟩ := h u hu
  simpa only [one_smul] using (hr .one .one).moderate_norm

theorem Travels.estimate [ArcTheory] (hf : Hol f U) {path : Hy (ℝ → S)}
    (h : Travels f U path) (hT : ∀ c : ℝ, Ev (c < T)) (p : ℝ) :
    Ev (‖rich (depth T) path 1 - path 0‖ ≤ (Real.exp 4 + 1) * stepR p) := by
  obtain ⟨w, q, ha, hw, hq, hr⟩ := h
  have hf := hf.arc ha hw
  obtain ⟨r, hr₀, hrq⟩ := exists_between hq
  obtain ⟨s, hs⟩ := hf.exists_price hr₀
  obtain ⟨m, hm⟩ := Archimedean.arch (p + 1 - s) (sub_pos.mpr hrq)
  rw [nsmul_eq_mul, sub_le_iff_le_add'] at hm
  let c := fun k => mon q ^ k • coeffZ (fun z => f (w z)) k
  let y : Hy (ℕ → S) := fun k => rep (c k)
  have he : Ev (∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖path t - ∑ k ∈ Finset.range m, t^k • y k‖ ≤ stepR p) := by
    refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
    have ht' : t ≲[thin] stepR 0 := by
      simp only [stepR_zero]
      exact .of_le (ht.mono fun h => h.1) (ht.mono fun h => h.2)
    obtain ⟨a, hr'⟩ := (Moderate.of_thin ht').exists_value
    have hp := hr'.price_iff.mpr ht'
    have hm' := hf.price_sub_sum_range_of_bound hr₀ hs hrq.le
      (show Price q (mon q * a) by simpa only [add_zero] using (Price.mon q).mul hp) m
    have hv : High p (f (w (mon q * a)) - ∑ k ∈ Finset.range m, a^k • c k) := by
      dsimp only [c]
      simp only [← mul_smul, ← mul_pow, mul_comm a (mon q)]
      exact hm'.high ((lt_add_one _).trans_le hm)
    have hread : Reads (f (w (mon q * a)) - ∑ k ∈ Finset.range m, a^k • c k)
        (path t - ∑ k ∈ Finset.range m, t^k • y k) :=
      (hr hp hr').sub (.sum fun k _ => (hr'.pow k).smul (.rep (c k)))
    exact (hread.norm_lt_stepR hv).mono fun h => h.le
  filter_upwards [deep hT m, he] with _ hd he
  exact rich_error _ m (Nat.le_succ_of_le hd) y he

theorem Routes.error [ArcTheory] (h : Routes f U g σ x) (hf : Hol f U)
    (hT : ∀ c : ℝ, Ev (c < T)) (hg : Ev (Continuous g)) :
    Flat ‖filterRaw T σ g x - g x‖ := by
  have : FiniteDimensional ℝ S := RepsCart.finiteDimensional (A:=B)
  apply flat_iff.mpr
  intro p
  have he : Ev (∀ u, ‖u‖ ≤ 1 →
      ‖rich (depth T) (fun t => g (x + t • (σ * u))) 1 - g x‖ ≤ (Real.exp 4 + 1) * stepR (p + 1)) :=
    ev_forall.mpr fun u => ev_imp.mpr fun hu => by
      simpa only [zero_smul, add_zero] using (h u hu).estimate hf hT (p + 1)
  refine thin_lt (.trans (.of_le (.of_forall (norm_nonneg _)) ?_)
    ((Budget.Bound.const (Real.exp 4 + 1)).mul_left .rfl)) (lt_add_one p)
  filter_upwards [he, hg] with _ he hg
  exact FilterProof.error hg he

variable [AddCommGroup A] [Module K A] [Prices A] [Cart A] [Reps A R] [RepsCart A R]

omit [NormedAddCommGroup S] [NormedSpace ℝ S] [AddCommGroup B] [Module K B]
  [Prices B] [Arcs B] [Cart B] [RepsCart B S] in
theorem travels_line {g : Hy (R → S)} (m : ModelsOn f g U)
    {a v : A} {y w : Hy R} (hy : Reads a y) (hv : Reads v w)
    {q : ℝ} (hq : 0 < q)
    (hu : Set.MapsTo (fun t => a + t • (mon (-q) • v)) delta U) :
    Travels f U (fun t => g (y + t • w)) := by
  refine ⟨_, _, .add (.const _) (.smul .id (.const _)), hu, hq, ?_⟩
  intro z hz t ht
  have hz' : mon q * z ∈ delta :=
    ⟨_, by simpa only [add_zero] using hq, (Price.mon q).mul hz⟩
  apply m (hu hz')
  beta_reduce
  rw [mul_comm (mon q), mul_smul, ← mul_smul (mon q), ← mon_add, add_neg_cancel, mon_zero,
    one_smul]
  exact hy.add (ht.smul hv)

end Paths

section Box

variable [Zoom] {B : Type} [Reps B S]
    {f : (ι → K) → B} {g : Hy ((ι → ℝ) → S)}
    {r : ι → ℝ} {a : ι → K} {T : Hy ℝ} {σ : Hy (ι → ℝ)}

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem routes_box (m : ModelsOn f g (box r a))
    (hs : ∀ i, σ i ≺[thin] stepR (r i))
    {b : ι → K} {x : Hy (ι → ℝ)} (hb : b ∈ box r a) (hx : Reads b x) :
    Routes f (box r a) g σ x := by
  choose s hs' using fun i => (Moderate.of_thin (hs i).bound).exists_value
  obtain ⟨q, hq, h⟩ : High 0 (fun i => s i * mon (-r i)) := by
    refine high_pi_iff.mpr fun i => ?_
    simpa using ((hs' i).high_iff.mpr (hs i)).mul_price (Price.mon (-r i))
  intro u hu
  have hut := bound_pi_iff.mp (show ‖u‖ ≲[thin] 1 from .of_le (.of_forall (norm_nonneg _)) hu)
  choose v hv using fun i =>
    (Moderate.of_thin (p := 0) (by simpa only [stepR_zero] using hut i)).exists_value
  refine travels_line m hx (show Reads (s * v) (σ * u) from fun i => (hs' i).mul (hv i)) hq ?_
  rw [← box_eq hb]
  refine mapsTo_line_box b fun i => ?_
  have hp : Price (q + r i) (s i) := by
    have pi : Price q (s i * mon (-r i)) := h i
    simpa only [mul_assoc, ← mon_add, neg_add_cancel, mon_zero, mul_one] using
      pi.mul (Price.mon (r i))
  have hv' : Price 0 (v i) :=
    (hv i).price_iff.mpr (by simpa only [stepR_zero] using hut i)
  simpa only [add_zero, neg_add_cancel_left] using! (Price.mon (-q)).mul (hp.mul hv')

variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] [RepsCart B S]

theorem filtered [ArcTheory] (m : ModelsOn f g (box r a)) (hf : Hol f (box r a))
    (hg : Ev (Continuous g)) (hT : ∀ c : ℝ, Ev (c < T))
    (hs : ∀ i, σ i ≺[thin] stepR (r i)) :
    ModelsOn f (filterRaw T σ g) (box r a) :=
  fun _ hb _ hx => (m hb hx).of_flat_norm ((routes_box m hs hb hx).error hf hT hg)

theorem tame_filtered (m : ModelsOn f g (box r a)) (hg : Ev (Continuous g))
    (hT : Moderate T) (hs : ∀ i, σ i ≺[thin] stepR (r i))
    (hσ : Ev (∀ i, 0 < σ i)) (hlo : ∀ i, ¬Flat (σ i)) :
    TameZ (filterRaw T σ g) (box r a) :=
  tame hT hσ hg hlo (fun _ hb _ hx => (routes_box m hs hb hx).moderate)

end Box

section Mesh

open Metric
omit [NormedSpace ℝ R]

variable {η : ℝ} {x y : R} {g h : R → S}

lemma weight_in (h : weight η x y ≠ 0) : dist x y ≤ η := by
  by_contra! hn
  exact h (by rw [weight, tent, max_eq_right (sub_nonpos.mpr hn.le), zero_div])

theorem mesh_local (he : Set.EqOn g h (closedBall x η)) :
    continuousizeRaw η g x = continuousizeRaw η h x := by
  unfold continuousizeRaw
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hz : weight η x y = 0
  · simp [hz]
  rw [he (mem_closedBall'.mpr (weight_in hz))]

lemma mesh_cont (hp : 0 < η) (g : R → S) : Continuous (continuousizeRaw η g) := by
  unfold continuousizeRaw weight tent
  refine continuous_finsetSum _ (fun _ _ =>
    (Continuous.div (by fun_prop) (by fun_prop)
      (fun _ => ((half_pos hp).trans_le (le_max_right _ _)).ne')).smul continuous_const)

variable [ProperSpace R]

lemma mesh_compact (η : ℝ) (g : R → S) : HasCompactSupport (continuousizeRaw η g) := by
  apply HasCompactSupport.of_support_subset_isCompact ((mesh R η).finite_toSet.isCompact_biUnion
    (fun y _ => isCompact_closedBall y η))
  intro x hx
  by_contra hn
  refine hx (Finset.sum_eq_zero fun y hy => ?_)
  have hz : weight η x y = 0 := by
    by_contra he
    exact hn (Set.mem_biUnion hy (mem_closedBall.mpr (weight_in he)))
  rw [hz, zero_smul]

lemma cover (hp : 0 < η) : ∀ x : R, ‖x‖ ≤ η⁻¹ → ∃ y ∈ mesh R η, dist x y ≤ η/2 := by
  unfold mesh
  split
  · rename_i h
    exact h.choose_spec
  rename_i h
  obtain ⟨t, -, ht, ht'⟩ := (isCompact_closedBall (0:R) η⁻¹).finite_cover_balls (half_pos hp)
  exfalso
  refine h ⟨ht.toFinset, fun x hx => ?_⟩
  obtain ⟨y, hy, hy'⟩ := Set.mem_iUnion₂.mp (ht' (mem_closedBall_zero_iff.mpr hx))
  exact ⟨y, ht.mem_toFinset.mpr hy, (mem_ball.mp hy').le⟩

lemma weight_sum (hp : 0 < η) (hx : ‖x‖ ≤ η⁻¹) :
    ∑ y ∈ mesh R η, weight η x y = 1 := by
  obtain ⟨y, hy, hd⟩ := cover hp x hx
  have hb : η/2 ≤ ∑ y ∈ mesh R η, tent η x y := by
    apply le_trans _ (Finset.single_le_sum (fun _ _ => le_max_right ..) hy)
    exact le_max_of_le_left (by linarith)
  unfold weight
  rw [← Finset.sum_div, max_eq_left hb, div_self ((half_pos hp).trans_le hb).ne']

lemma mesh_error (hp : 0 < η) (hx : ‖x‖ ≤ η⁻¹) {M : ℝ}
    (h : ∀ y, ‖y - x‖ ≤ η → ‖g y - g x‖ ≤ M) :
    ‖continuousizeRaw η g x - g x‖ ≤ M := by
  have he : continuousizeRaw η g x - g x = ∑ y ∈ mesh R η, weight η x y • (g y - g x) := by
    simp only [continuousizeRaw, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
      weight_sum hp hx, one_smul]
  rw [he]
  have hd : ∑ y ∈ mesh R η, weight η x y * M = M := by
    rw [← Finset.sum_mul, weight_sum hp hx, one_mul]
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum (fun y _ => ?_)).trans hd.le)
  by_cases hz : weight η x y = 0
  · simp [hz]
  have hw : 0 ≤ weight η x y :=
    div_nonneg (le_max_right ..) ((half_pos hp).le.trans (le_max_right ..))
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left (h y (by rw [← dist_eq_norm, dist_comm]; exact weight_in hz)) hw

end Mesh

section Continuousize

variable [Zoom]
    {A B : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [Reps A R] [RepsCart A R]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] [Reps B S] [RepsCart B S]

theorem continuousized {η : Hy ℝ} {g : Hy (R → S)} {f : A → B} {U : Set A}
    (m : ModelsOn f g U) (hp : Ev (0 < η)) (hf : Flat η) :
    ModelsOn f (continuousizeRaw η g) U := by
  intro a ha x hx
  have : FiniteDimensional ℝ R := RepsCart.finiteDimensional (A := A)
  have : ProperSpace R := FiniteDimensional.proper_real R
  have hb : Ev (‖x‖ ≤ η⁻¹) := by
    filter_upwards [hp, (hf.mul_left hx.moderate_norm).lt 0] with _ hp hs
    rw [stepR_zero] at hs
    rw [← one_div, le_div_iff₀ hp]
    exact (le_abs_self _).trans hs.le
  apply (m ha hx).of_flat_norm
  apply flat_iff.mpr
  intro p
  have he : Ev (∀ y, ‖y - x‖ ≤ η → ‖g y - g x‖ ≤ stepR (p + 1)) := by
    refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    have hr : Reads a y := hx.of_flat_norm
      (hf.of_bound (.of_le (.of_forall (norm_nonneg _)) hy))
    exact (((m ha hr).sub (m ha hx)).norm_lt_stepR (by rw [sub_self]; exact .zero)).mono
      fun h => h.le
  filter_upwards [hp, hb, he, stepR_lt (lt_add_one p)] with _ hp hb he hs
  rw [abs_norm]
  exact (mesh_error hp hb he).trans_lt hs

end Continuousize

lemma tiny_pos {s : ℝ} (hs : 0 < s) : 0 < tiny s :=
  lt_min (Real.exp_pos _) (half_pos hs)

theorem tiny_spec [Zoom] {s : Hy ℝ} {t : ℝ} (ht : 0 < t) (hp : Ev (0 < s))
    (hs : s ≐[thin] stepR t) :
    Ev (0 < tiny s) ∧ Flat (tiny s) := by
  obtain ⟨a, ha⟩ := (Moderate.of_thin hs.1).exists_value
  have hf := ha.flatGlue.flat_iff.mpr (K.flatGlue_small ⟨t, ht, ha.price_iff.mpr hs.1⟩)
  have htp : Ev (0 < tiny s) := hp.mono tiny_pos
  refine ⟨htp, hf.of_bound (.of_le (htp.mono fun h => h.le) ?_)⟩
  filter_upwards [hp] with _ hp
  rw [expNegInvGlue, ite_eq_right hp.not_ge]
  exact min_le_left ..

section Realize

variable (e : R ≃L[ℝ] (ι → ℝ)) {s : ℝ}

lemma radius_pos (hp : 0 < s) : 0 < radius e s :=
  div_pos (half_pos hp) (by positivity)

def widths (s : ℝ) : ι → ℝ := fun _ => radius e s

lemma radius_bound (hp : 0 < s) {u : ι → ℝ} (hu : ‖u‖ ≤ 1) :
    ‖e.symm (widths e s * u)‖ ≤ s/2 := by
  apply (e.symm.toContinuousLinearMap.le_opNorm _).trans
  change _ * ‖radius e s • u‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (radius_pos e hp)]
  calc
    _ ≤ (1 + ‖e.symm.toContinuousLinearMap‖) * (radius e s * 1) := by
      have := radius_pos e hp
      gcongr
      exact le_add_of_nonneg_left zero_le_one
    _ = _ := by rw [mul_one, radius, mul_div_cancel₀ _ (by positivity)]

theorem in_local (hp : 0 < s) {g h : R → S} {x : R}
    (he : Set.EqOn g h (Metric.closedBall x s)) :
    realizeIn e s g x = realizeIn e s h x := by
  unfold realizeIn
  apply local_eq
  intro u hu
  apply mesh_local
  rw [map_add, e.symm_apply_apply]
  apply he.mono
  apply Metric.closedBall_subset_closedBall'
  rw [dist_eq_norm, add_sub_cancel_left]
  rw [add_comm]
  exact (add_le_add (radius_bound e hp hu) (min_le_right _ _)).trans (add_halves _).le

theorem realize_local {g h : R → S} {x : R} (he : Set.EqOn g h (Metric.closedBall x s)) :
    realizeRaw s g x = realizeRaw s h x := by
  unfold realizeRaw
  split
  · split
    · exact in_local _ (by assumption) he
    · rfl
  · rfl

def setup (s : ℝ) (g : R → S) (z : ι → ℝ) :=
  continuousizeRaw (tiny s) g (e.symm z)

omit [Fintype ι] in
lemma setup_cont (hp : 0 < s) (g : R → S) : Continuous (setup e s g) :=
  (mesh_cont (tiny_pos hp) g).comp e.symm.continuous

theorem realize_spec (s : ℝ) (g : R → S) :
    ContDiff ℝ ∞ (realizeRaw s g) ∧ HasCompactSupport (realizeRaw s g) := by
  unfold realizeRaw
  split
  · rename_i hp
    split
    · let e := basis R
      have : ProperSpace R := FiniteDimensional.proper_real R
      have hc : HasCompactSupport (setup e s g) :=
        (mesh_compact ..).comp_homeomorph e.symm.toHomeomorph
      exact ⟨(smooth_out s⁻¹ (σ := widths e s) (fun _ => radius_pos e hp)
        (setup_cont e hp g)).comp e.contDiff, (compact_out s⁻¹
          (widths e s) hc).comp_homeomorph e.toHomeomorph⟩
    · exact ⟨contDiff_const, HasCompactSupport.zero⟩
  · exact ⟨contDiff_const, HasCompactSupport.zero⟩

theorem realize_map [FiniteDimensional ℝ S] {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (s : ℝ) (g : R → S) (L : S →ₗ[ℝ] W) :
    realizeRaw s (fun x => L (g x)) = fun x => L (realizeRaw s g x) := by
  funext x
  unfold realizeRaw
  split
  · rename_i hp
    split
    · let e := basis R
      change filterRaw s⁻¹ (widths e s) (setup e s _) (e x) = L _
      apply covariant s⁻¹ (.refl ..) _ (fun _ => rfl) (setup_cont e hp g)
      intro u _
      simp only [LinearEquiv.refl_apply, setup, continuousizeRaw, map_sum, map_smul]
      rfl
    · exact (map_zero _).symm
  · exact (map_zero _).symm

end Realize

section Disc

variable [Zoom] (e : R ≃L[ℝ] (ι → ℝ))
  {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [RepsCart A R]
  {B : Type} [Reps B S]
  {r t : ℝ} {a : A} {f : A → B} {s : Hy ℝ}

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem routes_disc {h : Hy (R → S)} (m : ModelsOn f h (disc r a)) (ht : r < t)
    (hp : Ev (0 < s)) (hs : s ≐[thin] stepR t)
    {b : A} {x : Hy R} (hb : b ∈ disc r a) (hx : Reads b x) :
    Routes f (disc r a) (fun z => h (e.symm z)) (widths e s) (e x) := by
  intro u hu
  let w : Hy R := e.symm (widths e s * u)
  have hw : ‖w‖ ≲[thin] stepR t := by
    apply Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_) hs.1
    filter_upwards [hu, hp] with _ hu hp
    exact (radius_bound e hp hu).trans (half_le_self hp.le)
  obtain ⟨v, hv⟩ := (Moderate.of_thin hw).exists_norm_value (A := A)
  simp only [map_add, map_smul, e.symm_apply_apply]
  apply travels_line m hx hv (sub_pos.mpr ht)
  rw [← disc_eq hb]
  apply mapsTo_line_disc
  have := (Price.mon (-(t - r))).smul (hv.price_norm_iff.mpr hw)
  simpa only [neg_sub, sub_add_cancel] using this

lemma bandwidth (ht : 0 < t) (hp : Ev (0 < s)) (hs : s ≐[thin] stepR t) :
    (∀ c : ℝ, Ev (c < s⁻¹)) ∧ Moderate s⁻¹ ∧ ¬Flat (radius e s) := by
  have hn : ¬Flat s := fun h =>
    not_flat_stepR t (h.of_bound (hs.2.mono thin_le_wide))
  refine ⟨fun c => ?_, moderate_inv hn, fun h => ?_⟩
  · have hc := thin_lt ((Budget.Bound.const c).mul_left hs.1) ht
    filter_upwards [hp, hc] with _ hp hc
    rw [← one_div, lt_div_iff₀ hp]
    rw [stepR_zero] at hc
    exact (le_abs_self _).trans_lt hc
  · have hf := h.mul_left (Moderate.const (2 * (1 + ‖e.symm.toContinuousLinearMap‖)))
    apply hn
    apply hf.congr
    refine .of_forall ?_
    unfold radius
    intro
    rw [mul_assoc, mul_div_cancel₀ _ (by positivity), mul_div_cancel₀ _ (by positivity)]

lemma precomp_tame {k : Hy ((ι → ℝ) → S)} {k' : Hy (R → S)} {x : Hy R} (n : ℕ)
    (he : Ev (k' = k ∘ e))
    (hc : Ev (ContDiff ℝ n k))
    (hd : Moderate ‖iteratedFDeriv ℝ n k (e x)‖) :
    Ev (ContDiffAt ℝ n k' x) ∧ Moderate ‖iteratedFDeriv ℝ n k' x‖ := by
  constructor
  · filter_upwards [he, hc] with _ he hc
    rw [he]
    exact (hc.comp e.contDiff).contDiffAt
  · apply (hd.mul (.const (‖e.toContinuousLinearMap‖ ^ n))).of_bound
    apply Budget.Bound.of_le (.of_forall (norm_nonneg _))
    filter_upwards [he, hc] with _ he hc
    rw [show k' = k ∘ e.toContinuousLinearMap from he,
      e.toContinuousLinearMap.iteratedFDeriv_comp_right hc x le_rfl]
    apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le ..).trans
    simp

theorem realized [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] [RepsCart B S]
    [ArcTheory] {g : Hy (R → S)} (m : ModelsOn f g (disc r a)) (hf : Hol f (disc r a))
    (ht : max r 0 < t) (hp : Ev (0 < s)) (hs : s ≐[thin] stepR t) :
    ModelsOn f (realizeRaw s g) (disc r a) ∧ TameZ (realizeRaw s g) (disc r a) := by
  have : FiniteDimensional ℝ R := RepsCart.finiteDimensional (A := A)
  let e := basis R
  obtain ⟨hr, ht⟩ := max_lt_iff.mp ht
  obtain ⟨hT, hM, hn⟩ := bandwidth e ht hp hs
  obtain ⟨het, hflat⟩ := tiny_spec ht hp hs
  have mh := continuousized m het hflat
  have hc : Ev (Continuous (setup e s g)) := hp.mono fun hp => setup_cont e hp g
  have hσ : Ev (∀ i, 0 < widths e s i) := hp.mono fun hp _ => radius_pos e hp
  have he : Ev (realizeRaw s g =
      filterRaw s⁻¹ (widths e s) (setup e s g) ∘ e) := by
    filter_upwards [hp] with _ hp
    rw [realizeRaw, ite_eq_left hp, dite_eq_left (by infer_instance)]
    rfl
  constructor
  · intro b hb x hx
    have h₀ : Reads (f b) (setup e s g (e x)) := by
      simp only [setup, e.symm_apply_apply]
      exact mh hb hx
    have h₁ := (routes_disc e mh hr hp hs hb hx).error hf hT hc
    exact (h₀.of_flat_norm h₁).congr (he.mono fun he => (congrFun he x).symm)
  · intro b hb x hx n
    exact precomp_tame e n he (cd hσ hc n)
      (tame_point hM hσ hc (fun _ => hn) (routes_disc e mh hr hp hs hb hx).moderate n)

end Disc

end FilterProof
end

public section

open FilterProof in
theorem filterTheory [ArcTheory] : FilterTheory where
  filterRaw_contDiff T := smooth_out T
  filterRaw_bound n := bound n
  filterRaw_local T := local_eq T
  filterRaw_compact T σ := compact_out T σ
  filterRaw_add T σ := add T σ
  filterRaw_affine := affine
  filterRaw_covariant T Q L _ _ _ _ _ _ hQ hg _ := covariant T Q L hQ hg
  filterRaw_boxRate hT := box_rate hT
  filterRaw_tame hT := tame hT
  filtered m := filtered m
  tame_filtered m := tame_filtered m
  continuousizeRaw_spec := by
    intro R _ _ _ S _ _ _ η hp g
    have : ProperSpace R := FiniteDimensional.proper_real R
    exact ⟨mesh_cont hp g, mesh_compact η g⟩
  continuousizeRaw_local _ := mesh_local
  continuousized m := continuousized m
  tiny_spec := tiny_spec
  realizeRaw_spec s g := realize_spec s g
  realizeRaw_local he := realize_local he
  realizeRaw_map s g L := realize_map s g L
  realized m := realized m

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.ZoomCalc.filterTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
