module

public import OAI.Analysis.Fourier.RectangularTorus.Hartley
public import Mathlib.Analysis.Calculus.SmoothSeries

/-! # Absolutely convergent Hartley series

Synthesis, differentiation and reconstruction from the Hartley coefficients,
including a quantitative estimate for rectangular-truncation errors. In particular
to get convergence through derivative order j it suffices to have d + 1 additional
derivatives.

Application: solve Poisson's equation in the smooth setting.
-/

open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis.Fourier

@[expose] public noncomputable section

namespace RectangularTorus

open Filter
open scoped ContDiff
open scoped FastNormed FastVector

variable {d : ℕ} {L : ℝ} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {f : V d → E}

/-! ## Rectangular Fourier truncations -/

section

/-- Fourier truncation. Defined over ℝ via the Hartley basis. -/
def perTrunc (L : ℝ) (N : ℕ) (f : V d → E) (x : V d) : E :=
  ∑ k ∈ perModes d N, perCas L k x • perHartley L f k

variable (L) (hL : 0 < L) (N : ℕ)

theorem perTrig_perTrunc (f : V d → E) : PerTrig L (perTrunc L N f) :=
  PerTrig.sum fun _ _ => .mode ..

theorem isPer_perTrunc (f : V d → E) : IsPer L (perTrunc L N f) :=
  (perTrig_perTrunc ..).isPer

theorem contDiff_perTrunc (f : V d → E) {n : WithTop ℕ∞} :
    ContDiff ℝ n (perTrunc L N f) :=
  (perTrig_perTrunc ..).contDiff

theorem continuous_perTrunc (f : V d → E) : Continuous (perTrunc L N f) :=
  (perTrig_perTrunc ..).continuous

variable {L} [CompleteSpace E]
include hL

theorem perHartley_perTrunc (f : V d → E) (k : Fin d → ℤ) :
    perHartley L (perTrunc L N f) k = if k ∈ perModes d N then perHartley L f k else 0 :=
  perHartley_mode_sum hL ..

end

/-! ## Synthesis -/

section

theorem tendsto_perModes (d : ℕ) : Tendsto (perModes d) atTop atTop := by
  apply tendsto_atTop.mpr
  intro t
  classical
  obtain ⟨C, hC⟩ := (t.image (fun k => ‖k‖)).exists_le
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C)]
    with N hN using fun k hk =>
      mem_perModes.mpr ((hC _ (Finset.mem_image_of_mem _ hk)).trans hN)

theorem tendstoUniformly_perHartley (hL : 0 < L) {ι : Type*} {l : Filter ι}
    {a : ι → V d → E} (ha : ∀ᶠ i in l, Continuous (a i)) (hf : Continuous f)
    (h : TendstoUniformlyOn a f l (perBox L)) :
    TendstoUniformly (fun i => perHartley L (a i)) (perHartley L f) l := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [ha, Metric.tendstoUniformlyOn_iff.mp h (ε / 3) (by positivity)]
    with i hi h k
  rw [dist_eq_norm, ← perHartley_sub L hf hi]
  exact (norm_perHartley_le_const hL (fun x hx =>
    (dist_eq_norm _ _).symm.trans_le (h x hx).le) k).trans_lt (by linarith only [hε])

/-- Real Hartley synthesis. Use with absolute summability. -/
def perSeries (L : ℝ) (c : (Fin d → ℤ) → E) (x : V d) : E :=
  ∑' k, perCas L k x • c k

theorem isPer_perSeries (L : ℝ) (c : (Fin d → ℤ) → E) : IsPer L (perSeries L c) :=
  IsPer.tsum fun k => (isPer_perCas L k).smul (.const _)

variable {c : (Fin d → ℤ) → E}

section
variable [CompleteSpace E]

theorem continuous_perSeries (L : ℝ) (hc : Summable (fun k => ‖c k‖)) :
    Continuous (perSeries L c) :=
  continuous_tsum (fun k => (continuous_perCas L k).smul continuous_const)
    (hc.mul_left 2) (fun _ _ => norm_perMode_le ..)

theorem tendstoUniformly_perSeries (L : ℝ) (hc : Summable (fun k => ‖c k‖)) :
    TendstoUniformly (fun s x => ∑ k ∈ s, perCas L k x • c k) (perSeries L c) atTop :=
  tendstoUniformly_tsum (hc.mul_left 2) (fun _ _ => norm_perMode_le ..)

theorem hasSum_perSeries (L : ℝ) (hc : Summable (fun k => ‖c k‖)) (x : V d) :
    HasSum (fun k => perCas L k x • c k) (perSeries L c x) :=
  (tendstoUniformly_perSeries L hc).tendsto_at x

variable (hL : 0 < L)
include hL

theorem perHartley_perSeries (hc : Summable (fun k => ‖c k‖)) :
    perHartley L (perSeries L c) = c := by
  have hcon (s : Finset _) : Continuous (fun x => ∑ k ∈ s, perCas L k x • c k) :=
    (PerTrig.sum (fun k _ => .mode (L := L) k (c k))).continuous
  have h := tendstoUniformly_perHartley hL (Eventually.of_forall hcon)
    (continuous_perSeries L hc) (tendstoUniformly_perSeries L hc).tendstoUniformlyOn
  funext k
  apply tendsto_nhds_unique (h.tendsto_at k)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_finset_mem_atTop k] with s hs
  exact ((perHartley_mode_sum hL s c k).trans (ite_eq_left hs)).symm

variable (hf : Continuous f) (hp : IsPer L f)
  (hs : Summable (fun k => ‖perHartley L f k‖))
include hf hp hs

theorem perSeries_perHartley : perSeries L (perHartley L f) = f :=
  eq_of_perHartley hL (continuous_perSeries L hs) hf (isPer_perSeries L _) hp
    (congrFun (perHartley_perSeries hL hs))

theorem hasSum_perHartley_of_summable (x : V d) :
    HasSum (fun k => perCas L k x • perHartley L f k) (f x) := by
  simpa only [perSeries_perHartley hL hf hp hs] using hasSum_perSeries L hs x

end

/-! ## Derivatives -/

theorem fderiv_perMode (L : ℝ) (k : Fin d → ℤ) (v : E) :
    fderiv ℝ (fun y => perCas L k y • v) =
      fun x => perCas L (-k) x • (innerSL ℝ (perFreq L k)).smulRight v := by
  funext x
  rw [(((contDiff_perCas L k).differentiable one_ne_zero x).hasFDerivAt.smul_const v).fderiv]
  ext w
  simp only [ContinuousLinearMap.smulRight_apply, fderiv_perCas, dot_eq_inner,
    smul_apply, innerSL_apply_apply]
  rw [mul_comm, mul_smul]

theorem norm_iteratedFDeriv_perMode_le (L : ℝ) (k : Fin d → ℤ) (v : E)
    (j : ℕ) (x : V d) :
    ‖iteratedFDeriv ℝ j (fun y => perCas L k y • v) x‖ ≤
      2 * (‖perFreq L k‖ ^ j * ‖v‖) := by
  induction j generalizing k E with
  | zero =>
    rw [norm_iteratedFDeriv_zero, pow_zero, one_mul]
    exact norm_perMode_le ..
  | succ j ih =>
    rw [← norm_iteratedFDeriv_fderiv, fderiv_perMode]
    apply (ih ..).trans_eq
    rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, perFreq_neg, norm_neg,
      pow_succ, mul_assoc (a := ‖perFreq L k‖ ^ j)]

/-- Absolute summability after frequency multipliers through order `n`. -/
def SummableModes (L : ℝ) (n : ℕ∞) (c : (Fin d → ℤ) → E) : Prop :=
  ∀ j : ℕ, j ≤ n → Summable (fun k => ‖perFreq L k‖ ^ j * ‖c k‖)

variable {n : ℕ∞}

omit [NormedSpace ℝ E] in
theorem SummableModes.base (h : SummableModes L n c) : Summable (fun k => ‖c k‖) := by
  simpa using h 0 (by simp)

variable [CompleteSpace E]

theorem contDiff_perSeries (h : SummableModes L n c) :
    ContDiff ℝ (n : WithTop ℕ∞) (perSeries L c) :=
  contDiff_tsum (fun k => (PerTrig.mode k (c k)).contDiff)
    (fun j hj => (h j hj).mul_left 2)
    (fun _ _ _ _ => norm_iteratedFDeriv_perMode_le ..)

theorem tendstoUniformly_iteratedFDeriv_perSeries (h : SummableModes L n c)
    {j : ℕ} (hj : j ≤ n) :
    TendstoUniformly
      (fun s => iteratedFDeriv ℝ j (fun y => ∑ k ∈ s, perCas L k y • c k))
      (iteratedFDeriv ℝ j (perSeries L c)) atTop := by
  let a k y := perCas L k y • c k
  have ha k : PerTrig L (a k) := .mode ..
  have hs : iteratedFDeriv ℝ j (perSeries L c) =
      fun x => ∑' k, iteratedFDeriv ℝ j (a k) x :=
    funext (iteratedFDeriv_tsum_apply (fun k => (ha k).contDiff)
      (fun i hi => (h i hi).mul_left 2)
      (fun _ _ _ _ => norm_iteratedFDeriv_perMode_le ..) hj)
  have hs' s : iteratedFDeriv ℝ j (fun y => ∑ k ∈ s, perCas L k y • c k) =
      fun x => ∑ k ∈ s, iteratedFDeriv ℝ j (a k) x :=
    funext fun _ => iteratedFDeriv_fun_sum_apply (fun k _ => (ha k).contDiff.contDiffAt)
  rw [hs, funext hs']
  exact tendstoUniformly_tsum ((h j hj).mul_left 2)
    (fun _ _ => norm_iteratedFDeriv_perMode_le ..)

omit [CompleteSpace E] in
theorem norm_iteratedFDeriv_perTrunc_le (L : ℝ) (N : ℕ) (f : V d → E)
    (j : ℕ) (x : V d) :
    ‖iteratedFDeriv ℝ j (perTrunc L N f) x‖ ≤
      2 * ∑ k ∈ perModes d N, ‖perFreq L k‖ ^ j * ‖perHartley L f k‖ := by
  unfold perTrunc
  rw [Finset.mul_sum, iteratedFDeriv_fun_sum_apply]
  · exact (norm_sum_le ..).trans (Finset.sum_le_sum
      (fun _ _ => norm_iteratedFDeriv_perMode_le ..))
  · exact fun k _ => (PerTrig.mode ..).contDiff.contDiffAt

variable (hL : 0 < L) (hf : Continuous f) (hp : IsPer L f)
  (hs : SummableModes L n (perHartley L f))
include hL hf hp hs

theorem tendstoUniformly_iteratedFDeriv_perTrunc_of_summableModes {j : ℕ} (hj : j ≤ n) :
    TendstoUniformly (fun N => iteratedFDeriv ℝ j (perTrunc L N f))
      (iteratedFDeriv ℝ j f) atTop := by
  have h := tendstoUniformly_iteratedFDeriv_perSeries hs hj
  rw [perSeries_perHartley hL hf hp hs.base] at h
  exact fun u hu => (tendsto_perModes d).eventually (h u hu)

end

/-! ## Reconstruction -/

variable (hL : 0 < L)
include hL

theorem tendsto_norm_perFreq :
    Tendsto (fun k : Fin d → ℤ => ‖perFreq L k‖) cofinite atTop := by
  apply tendsto_atTop.mpr
  intro R
  obtain ⟨n, hn⟩ := exists_nat_gt (L * R)
  filter_upwards [(perModes d n).eventually_cofinite_notMem] with k hk
  have h : (n : ℝ) ≤ ‖k‖ := (not_le.mp (mt mem_perModes.mpr hk)).le
  exact le_of_mul_le_mul_left ((hn.le.trans h).trans (norm_le_mul_norm_perFreq hL k)) hL

omit [NormedSpace ℝ E] in
theorem SummableModes.of_highest {c : (Fin d → ℤ) → E} {j : ℕ}
    (h : Summable (fun k => ‖perFreq L k‖ ^ j * ‖c k‖)) :
    SummableModes L j c := by
  intro i hi
  apply h.of_norm_bounded_eventually
  filter_upwards [(tendsto_norm_perFreq hL).eventually (eventually_ge_atTop 1)] with k hk
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk (by exact_mod_cast hi)) (norm_nonneg _)

variable [CompleteSpace E]

/-- Absolute-sum bound on the jth Fréchet derivative, with no factors depending
on the order beyond the frequency power itself. We assume continuity but need not
assume differentiability: this follows from the same synthesis proof. -/
theorem norm_iteratedFDeriv_le_perHartley (hf : Continuous f) (hp : IsPer L f)
    (j : ℕ) {C : ℝ}
    (h : ∀ s : Finset _, ∑ k ∈ s, ‖perFreq L k‖ ^ j * ‖perHartley L f k‖ ≤ C)
    (x : V d) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ 2 * C := by
  have hs := SummableModes.of_highest hL
    (summable_of_sum_le (fun _ => mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)) h)
  have ht := tendstoUniformly_iteratedFDeriv_perTrunc_of_summableModes hL hf hp hs le_rfl
  exact le_of_tendsto' (ht.tendsto_at x).norm fun N =>
    (norm_iteratedFDeriv_perTrunc_le L N f j x).trans (by gcongr; exact h _)

theorem perHartley_sub_perTrunc (hf : Continuous f) (N : ℕ) (k : Fin d → ℤ) :
    perHartley L (f - perTrunc L N f) k = if k ∉ perModes d N then perHartley L f k else 0 := by
  refine (perHartley_sub L hf (continuous_perTrunc ..) k).trans ?_
  rw [perHartley_perTrunc hL, ite_not]
  split <;> simp

theorem norm_iteratedFDeriv_sub_perTrunc_le (hf : Continuous f) (hp : IsPer L f)
    (j N : ℕ) {C : ℝ}
    (h : ∀ s : Finset _, (∀ k ∈ s, k ∉ perModes d N) →
      ∑ k ∈ s, ‖perFreq L k‖ ^ j * ‖perHartley L f k‖ ≤ C)
    (x : V d) :
    ‖iteratedFDeriv ℝ j (f - perTrunc L N f) x‖ ≤ 2 * C := by
  apply norm_iteratedFDeriv_le_perHartley hL (hf.sub (continuous_perTrunc ..))
    (hp.sub (isPer_perTrunc L N f))
  intro s
  simp only [perHartley_sub_perTrunc hL hf, apply_ite (‖·‖), norm_zero, mul_ite, mul_zero,
    ← Finset.sum_filter]
  exact h _ (fun k hk => (Finset.mem_filter.mp hk).2)

theorem summableModes_perHartley (j : ℕ) (hf : ContDiff ℝ (d + 1 + j : ℕ) f) (hp : IsPer L f) :
    SummableModes L j (perHartley L f) := by
  apply SummableModes.of_highest hL
  apply summable_of_perFreq hL (Nat.lt_succ_self d) (by intro k; positivity)
  intro k
  rw [← mul_assoc, ← pow_add]
  exact perHartley_decay hL _ hf hp k

/-- Rectangular partial sums converge uniformly through order j. -/
theorem tendstoUniformly_iteratedFDeriv_perTrunc (j : ℕ)
    (hf : ContDiff ℝ (d + 1 + j : ℕ) f) (hp : IsPer L f) :
    TendstoUniformly (fun N => iteratedFDeriv ℝ j (perTrunc L N f))
      (iteratedFDeriv ℝ j f) atTop :=
  tendstoUniformly_iteratedFDeriv_perTrunc_of_summableModes hL hf.continuous hp
    (summableModes_perHartley hL j hf hp) le_rfl

theorem summableModes_perHartley_infty (hf : ContDiff ℝ ∞ f) (hp : IsPer L f) :
    SummableModes L ⊤ (perHartley L f) :=
  fun j _ => summableModes_perHartley hL j (hf.of_le (by exact_mod_cast le_top)) hp j le_rfl

section
variable (hf : ContDiff ℝ (d + 1 : ℕ) f) (hp : IsPer L f)
include hf hp

theorem summable_norm_perHartley : Summable (fun k => ‖perHartley L f k‖) :=
  (summableModes_perHartley hL 0 hf hp).base

/-- Pointwise reconstruction. -/
theorem hasSum_perHartley (x : V d) :
    HasSum (fun k => perCas L k x • perHartley L f k) (f x) :=
  hasSum_perHartley_of_summable hL hf.continuous hp (summable_norm_perHartley hL hf hp) x

end

/-! ## Quantitative bounds -/

section
variable {s : ℕ} (j : ℕ) (hs : d < s) (hf : ContDiff ℝ (s + j : ℕ) f) (hp : IsPer L f)
  {A : ℝ} (hA : perAvg L (fun x => ‖iteratedFDeriv ℝ (s + j) f x‖) ≤ A)
  {R : ℝ} (hR : 1 ≤ R)
include hs hf hp hA hR

theorem perHartley_tail {t : Finset (Fin d → ℤ)} (ht : ∀ k ∈ t, R ≤ ‖k‖) :
    ∑ k ∈ t, ‖perFreq L k‖ ^ j * ‖perHartley L f k‖ ≤
      4 * (5 * R) ^ d * (L / R) ^ s * A := by
  have : 0 ≤ A := (perAvg_nonneg hL (fun _ _ => norm_nonneg _)).trans hA
  have h2 : 0 ≤ 2 * A := by positivity
  have h k : ‖perFreq L k‖ ^ s * (‖perFreq L k‖ ^ j * ‖perHartley L f k‖) ≤ 2 * A := by
    rw [← mul_assoc, ← pow_add]
    exact (perHartley_decay hL _ hf hp k).trans (by gcongr)
  exact (sum_le_perFreq_tail hL hs hR ht h2 (fun _ _ => by positivity)
    (fun k _ => h k)).trans_eq (by ring)

/-- Quantitative truncation error in terms of the L¹ size of a higher derivative
(order s+j, with s > d). R is a real lower bound (at least 1) on cutoff plus one. -/
theorem perTrunc_error {N : ℕ} (hN : R ≤ N + 1) (x : V d) :
    ‖iteratedFDeriv ℝ j (f - perTrunc L N f) x‖ ≤ 8 * (5 * R) ^ d * (L / R) ^ s * A :=
  (norm_iteratedFDeriv_sub_perTrunc_le hL hf.continuous hp j N
    (fun _ ht => perHartley_tail hL j hs hf hp hA hR
      (fun k hk => hN.trans (le_norm_of_notMem_perModes (ht k hk)))) x).trans_eq (by ring)

omit hA in
theorem perTrunc_error_const
    (hb : ∀ x ∈ perBox L, ‖iteratedFDeriv ℝ (s + j) f x‖ ≤ A)
    {N : ℕ} (hN : R ≤ N + 1) (x : V d) :
    ‖iteratedFDeriv ℝ j (f - perTrunc L N f) x‖ ≤ 8 * (5 * R) ^ d * (L / R) ^ s * A :=
  perTrunc_error hL j hs hf hp
    (perAvg_le_const hL (hf.continuous_iteratedFDeriv le_rfl).norm hb) hR hN x

end

/-! ## The periodic Poisson problem -/

/-- Solve the smooth Poisson problem by division on nonzero modes. -/
theorem exists_per_coordLaplacian (hf : ContDiff ℝ ∞ f) (hp : IsPer L f) :
    ∃ u, ContDiff ℝ ∞ u ∧ IsPer L u ∧ perAvg L u = 0 ∧
      ∀ x, coordLaplacian u x = f x - perAvg L f := by
  let c k := (-‖perFreq L k‖ ^ 2)⁻¹ • perHartley L f k
  have hc : SummableModes L ⊤ c := by
    intro j hj
    apply (summableModes_perHartley_infty hL hf hp j hj).of_norm_bounded_eventually
    filter_upwards [(tendsto_norm_perFreq hL).eventually (eventually_ge_atTop 1)] with k hk
    rw [Real.norm_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [c, norm_smul, norm_inv, norm_neg, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (one_le_pow₀ hk))
  have hu := contDiff_perSeries hc
  have hpu := isPer_perSeries L c
  have he := perHartley_perSeries hL hc.base
  refine ⟨_, hu, hpu, ?_, ?_⟩
  · simpa [c] using congrFun he 0
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ :=
    WithTop.coe_le_coe.mpr (le_top (a := (2 : ℕ∞)))
  refine congrFun (eq_of_perHartley hL (contDiff_coordLaplacian hu (m := 0) (by simp)).continuous
    (hf.continuous.sub continuous_const) hpu.coordLaplacian (hp.sub (.const _)) ?_)
  intro k
  refine Eq.trans (perHartley_coordLaplacian hL (hu.of_le h2) hpu k) (Eq.trans ?_
    (perHartley_sub L hf.continuous continuous_const k).symm)
  rw [perHartley_const hL, he]
  by_cases hk : k = 0
  · simp [hk]
  have hn := norm_pos_iff.mpr (perFreq_ne_zero hL hk)
  rw [ite_eq_right hk, sub_zero]
  exact smul_inv_smul₀ (neg_ne_zero.mpr (pow_pos hn 2).ne') _

end RectangularTorus

end

end OAI.Analysis.Fourier
