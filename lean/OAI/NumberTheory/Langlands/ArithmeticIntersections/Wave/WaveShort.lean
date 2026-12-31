module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Wave.WaveGauge
public import OAI.NumberTheory.Langlands.CompactURep
public import OAI.NumberTheory.Langlands.UnitaryDualUnit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Spectrum
import OAI.NumberTheory.Langlands.URep.URepBasic
import OAI.NumberTheory.Langlands.FourierNorm
import OAI.NumberTheory.Langlands.Matrix.Frobenius
import OAI.NumberTheory.Langlands.PeterWeylDual
import OAI.NumberTheory.Langlands.LieAlg.LieExp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModeTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModeCost
import OAI.NumberTheory.Langlands.ShortGap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraTrivial
import OAI.NumberTheory.Langlands.Beta

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Wave

/-! Gauges by finite sums of character gaps. -/

@[expose] public section

variable {G : Type*} [Group G] [TopologicalSpace G]

/- Defect from maximal real normalized character. -/
def gap (ρ : UDual G) (g : G) : ℝ := 1 - (ρ.char g / ρ.dim).re

lemma continuous_gap (ρ : UDual G) : Continuous (gap ρ) :=
  continuous_const.sub (Complex.continuous_re.comp (ρ.urep.continuous_char.div_const _))

open scoped _root_.Matrix Analysis.Langlands.Frobenius

private lemma gap_norm (ρ : UDual G) (g : G) :
    gap ρ g = ‖ρ.ρ g - 1‖ ^ 2 / (2 * ρ.dim) := by
  have hd : 0 < (ρ.dim : ℝ) := by exact_mod_cast ρ.dim_pos
  have h := trace_conjTranspose_mul_self (ρ.ρ g - 1)
  have u : (ρ.ρ g)ᴴ * ρ.ρ g = 1 := (ρ.urep.unitary g).1
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, sub_mul, mul_sub, u, mul_one,
    one_mul, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_one,
    Fintype.card_fin, Matrix.trace_conjTranspose] at h
  have b := congrArg Complex.re h
  simp only [Complex.sub_re, Complex.natCast_re, Complex.ofReal_re] at b
  unfold gap
  rw [Complex.div_natCast_re]
  field_simp
  change (ρ.dim - (ρ.char g).re) - ((ρ.char g).re - ρ.dim) = ‖ρ.ρ g - 1‖ ^ 2 at b
  linarith

lemma gap_nonneg (ρ : UDual G) (g : G) : 0 ≤ gap ρ g := by
  rw [gap_norm]; positivity

private lemma gap_pow (ρ : UDual G) (g : G) (n : ℕ) :
    gap ρ (g ^ n) ≤ (n : ℝ) ^ 2 * gap ρ g := by
  rw [gap_norm, gap_norm, ← mul_div_assoc, ← mul_pow]
  refine div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) ?_ _) (by positivity)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (ρ.ρ g) _).trans
    apply add_le_add_left
    rw [pow_succ, map_mul,
      show _ - _ = (ρ.ρ (g ^ n) - 1) * ρ.ρ g by rw [sub_mul, one_mul],
      Matrix.frobenius_norm_mul_unitary _ (ρ.urep.unitary g)]
    exact ih

def gaugeOf (F : Finset (UDual G)) (g : G) : ℝ :=
  ∑ ρ ∈ F, gap ρ g

private lemma cg (F : Finset (UDual G)) : Continuous (gaugeOf F) :=
  continuous_finsetSum _ (fun ρ _ => continuous_gap ρ)

private lemma ng (F : Finset (UDual G)) (g : G) : 0 ≤ gaugeOf F g :=
  Finset.sum_nonneg (fun ρ _ => gap_nonneg ρ g)

variable [IsMatrixLie G] [CompactSpace G]

private lemma finite_cover {K : Set G} (hk : IsCompact K) (hz : 1 ∉ K) :
    ∃ (F : Finset (UDual G)) (c : ℝ), 0 < c ∧ ∀ g ∈ K, c ≤ gaugeOf F g := by
  obtain ⟨F, hF⟩ := hk.elim_finite_subcover
    (fun ρ => {g | 0 < gap ρ g})
    (fun ρ => isOpen_lt continuous_const (continuous_gap ρ)) (by
      intro g hg
      obtain ⟨ρ, hρ⟩ := exists_udual_separates (show g ≠ 1 from by rintro rfl; contradiction)
      rw [map_one] at hρ
      refine mem_iUnion.mpr ⟨ρ, ?_⟩
      change 0 < gap _ _
      rw [gap_norm]
      have := ρ.dim_pos
      exact div_pos (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hρ)) _) (by positivity))
  refine ⟨F, hk.exists_forall_le' (cg F).continuousOn ?_⟩
  intro g hg
  obtain ⟨ρ, hρ, p⟩ := mem_iUnion₂.mp (hF hg)
  exact p.trans_le (Finset.single_le_sum (fun ρ _ => gap_nonneg ρ g) hρ)

open LieAlg

private lemma step {a R : ℝ} (ha : 0 < a) (h : a < R / 2) :
    ∃ n : ℕ, R / 2 ≤ n * a ∧ n * a < R := by
  have p : 0 < R / 2 := ha.trans h
  exact ⟨_, (div_le_iff₀ ha).mp (Nat.le_ceil _), calc
    _ < (R / 2 / a + 1) * a := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (by positivity)) ha
    _ < R := by rw [add_mul, div_mul_cancel₀ _ ha.ne']; linarith⟩

/- Faithful gauge as finite sum of character gaps. First get a lower bound away from
1 using Peter–Weyl and compactness. For the lower bound near 1, instead of computing
the Hessian as in P1, raise to a power to land away from 1 (`step` on norm of log)
and use `gap_pow`. -/
lemma exists_gauge : ∃ F : Finset (UDual G), Gauge (gaugeOf F) := by
  obtain ⟨R, r, lr⟩ := Metric.mem_nhds_iff.mp (eventually_log_exp (G := G))
  obtain ⟨U, u, o, m⟩ := mem_nhds_iff.mp (eventually_exp_log.and
    (tendsto_log.norm.eventually (gt_mem_nhds (show ‖(0 : LieAlg G)‖ < R / 2 by
      rw [norm_zero]; positivity))))
  obtain ⟨F, c, p, h⟩ := finite_cover o.isClosed_compl.isCompact (not_not.mpr m)
  have b (g : G) (hg : g ∈ U) :
      ‖log g‖ ^ 2 ≤ R ^ 2 / c * gaugeOf F g := by
    have ng := ng F g
    rcases (norm_nonneg (log g)).eq_or_lt with z|z
    · rw [← z]; norm_num; positivity
    obtain ⟨n, lo, hi⟩ := step z (u hg).2
    have hn : ‖n • log g‖ = n * ‖log g‖ := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul]
      simp
    have out : g ^ n ∈ Uᶜ := by
      have e : log (exp (n • log g)) = n • log g := lr (by simpa [Metric.mem_ball, hn])
      rw [exp_nsmul, (u hg).1] at e
      intro bad
      have s : ‖log (g ^ n)‖ < R / 2 := (u bad).2
      rw [e, hn] at s
      exact s.not_ge lo
    have b' : c ≤ (n : ℝ) ^ 2 * gaugeOf F g := by
      apply (h _ out).trans
      rw [gaugeOf, gaugeOf, Finset.mul_sum]
      exact Finset.sum_le_sum (fun ρ _ => gap_pow ρ g n)
    rw [div_mul_eq_mul_div, le_div_iff₀ p]
    apply (mul_le_mul_of_nonneg_left b' (sq_nonneg _)).trans
    rw [← mul_assoc, mul_comm _ ((n : ℝ) ^ 2), ← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hi.le _) ng
  have pos (g : G) (hg : g ≠ 1) : 0 < gaugeOf F g := by
    by_cases mem : g ∈ U
    · have : log g ≠ 0 := fun z => hg (by rw [← (u mem).1, z, exp_zero])
      exact pos_of_mul_pos_right ((sq_pos_of_ne_zero (norm_ne_zero_iff.mpr this)).trans_le
        (b g mem)) (by positivity)
    · exact p.trans_le (h _ mem)
  refine ⟨F, ng F, ?_, cg F, ?_, ?_, ?_, R ^ 2 / c, by positivity,
    (eventually_mem_set.mpr (o.mem_nhds m)).mono b⟩
  · simp [gaugeOf, gap_norm]
  · intro k g
    refine Finset.sum_congr rfl (fun ρ _ => ?_)
    have e : ρ.char (k * g * k⁻¹) = ρ.char g := ρ.urep.char_conj k g
    simp only [gap, e]
  · intro g
    refine Finset.sum_congr rfl (fun ρ _ => ?_)
    have e : ρ.char g⁻¹ = conj (ρ.char g) := ρ.urep.char_inv g
    simp [gap, e]
  · intro V hv
    obtain ⟨V', s, o', m'⟩ := mem_nhds_iff.mp hv
    obtain ⟨d, pd, hd⟩ := o'.isClosed_compl.isCompact.exists_forall_le' (cg F).continuousOn
      (fun g hg => pos g (by rintro rfl; exact hg m'))
    exact ⟨d, pd, fun g hg => hd g (fun bad => hg (s bad))⟩

end

/-! Shrinking time tests yield gap moments. -/

@[expose] public section

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
open ProbabilityTheory
variable {S : Set Nat.Primes} {h : Nat.Primes → Measure G} {w : Kernel ℝ G}

/- Mean gap at positive displacement x. -/
def defect (w : Kernel ℝ G) (ρ : UDual G) (x : ℝ) : ℝ :=
  1 - (charMoment (w x) ρ).re

def debt (S : Set Nat.Primes) (h : Nat.Primes → Measure G) (ρ : UDual G) : ℝ :=
  modeResidual S h ρ 0 - modeResidual S h 1 0

/- Corrected residual difference. Will be the gap integral needed from the slice
(before dividing by 2 to account for double counting in second differences). -/
def rate (S : Set Nat.Primes) (h : Nat.Primes → Measure G) (w : Kernel ℝ G) (ρ : UDual G) :
    ℝ :=
  debt S h ρ - 2 * (∫ x, defect w ρ x ∂betaMeasure S)

private def tiny (S : Set Nat.Primes) (h : Nat.Primes → Measure G)
    (B : ℝ → ℝ) (ρ : UDual G) : ℝ :=
  shortCoeff (modeMeasure S h ρ) (poleCoeff ρ) B

private def uncaptured (w : Kernel ℝ G) (B : ℝ → ℝ) (ρ : UDual G) (x : ℝ) : ℝ :=
  (1 - shortCorr B x) * defect w ρ x

variable [BorelSpace G]

/- Short cost coefficient difference = residual difference minus twice uncaptured
gap, the latter computed with weight (1 − short autocorrelation) against β. -/
private lemma tiny_identity
    (hs : IsSpectrum S h) (hw : HasResidualLaw S h w) (ρ : UDual G)
    {B} (b : ShortTest B) (z : shortCorr B 0 = 1) :
    Integrable (uncaptured w B ρ) (betaMeasure S) ∧
    tiny S h B ρ - tiny S h B 1 =
      debt S h ρ - 2 * (∫ x, uncaptured w B ρ x ∂betaMeasure S) := by
  have := hw.prob
  have v := hw.beta_oscillation hs.sparse ρ
  have i := b.beta_integrable hs.sparse
  rw [z] at i
  have j : Integrable (fun x => (1 - shortCorr B x) * (charMoment (w x) ρ).re)
      (betaMeasure S) :=
    i.mono (i.1.mul (Complex.continuous_re.measurable.comp v.measurable).aestronglyMeasurable)
      (.of_forall fun x => by
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _)
          ((Complex.abs_re_le_norm _).trans (v.bound x)))
  unfold uncaptured
  simp_rw [defect, mul_sub, mul_one]
  refine ⟨i.sub j, ?_⟩
  rw [tiny, tiny, debt, b.beta_formula (hs.pair ρ) v, b.beta_formula (hs.pair 1)
      (hw.beta_oscillation hs.sparse 1), z, integral_sub i j]
  simp_rw [charMoment_one, Complex.one_re, mul_one]
  ring

variable [IsTopologicalGroup G]

private lemma tiny_res (hs : IsSpectrum S h) {B} (b : ShortTest B) :
    HasResolvent (tiny S h B) (tiny S h B 1) := by
  unfold tiny
  rw [hs.modeMeasure_one, poleCoeff_one]
  exact hs.resolvent B b

/- Resolvent lower bound on coefficient difference gives integrability of
gap in limit via Fatou; then dominated convergence gives the exact limit. -/
private lemma tiny_limit (hs : IsSpectrum S h) (hw : HasResidualLaw S h w)
    (B : ℕ → ℝ → ℝ) (b : ∀ n, ShortTest (B n)) (z : ∀ n, shortCorr (B n) 0 = 1)
    (d : Tendsto (fun n => Metric.diam (tsupport (B n))) atTop (𝓝 0)) (ρ : UDual G) :
    Integrable (defect w ρ) (betaMeasure S) ∧
    Tendsto (fun n => tiny S h (B n) ρ - tiny S h (B n) 1) atTop (𝓝 (rate S h w ρ)) := by
  let f (n : ℕ) := uncaptured w (B n) ρ
  have id (n) := tiny_identity hs hw ρ (b n) (z n)
  have pos (x) : 0 ≤ defect w ρ x := sub_nonneg.mpr
    ((Complex.re_le_norm _).trans ((hw.beta_oscillation hs.sparse ρ).bound x))
  have fp (n) (x) : 0 ≤ f n x :=
    mul_nonneg (sub_nonneg.mpr (((b n).corr_le x).trans_eq (z n))) (pos x)
  have t : ∀ᵐ x ∂betaMeasure S, Tendsto (fun n => f n x) atTop (𝓝 (defect w ρ x)) := by
    filter_upwards [betaMeasure_ae_pos S] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [d.eventually (gt_mem_nhds (abs_pos.mpr hx.ne'))] with n hn
    have hz : shortCorr (B n) x = 0 := by
      by_contra ne
      exact (not_le.mpr hn) ((b n).corr_span ne)
    simp [f, uncaptured, hz]
  have fi (n) : Integrable (f n) (betaMeasure S) := (id n).1
  have i : Integrable (defect w ρ) (betaMeasure S) := by
    refine integrable_of_tendsto t (fun n => (fi n).1) ?_
    apply ne_of_lt
    apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := debt S h ρ / 2))
    rw [← liminf_const (b := ENNReal.ofReal (debt S h ρ / 2)) (f := atTop (α := ℕ))]
    refine liminf_le_liminf ?_
    refine .of_forall (fun n => ?_)
    rw [← ofReal_integral_norm_eq_lintegral_enorm (fi n)]
    simp_rw [Real.norm_of_nonneg (fp n _)]
    apply ENNReal.ofReal_le_ofReal
    unfold f
    linarith [(id n).2, (tiny_res hs (b n)).le ρ]
  have lim := tendsto_integral_of_dominated_convergence (defect w ρ) (fun n => (fi n).1) i
    (fun n => .of_forall fun x => by
      rw [Real.norm_of_nonneg (fp n x)]
      exact mul_le_of_le_one_left (pos x) (sub_le_self _ ((b n).corr_nonneg x))) t
  exact ⟨i, (tendsto_const_nhds.sub (lim.const_mul 2)).congr (fun n => (id n).2.symm)⟩

private lemma gap_limit (hs : IsSpectrum S h) (hw : HasResidualLaw S h w) :
    (∀ ρ, Integrable (defect w ρ) (betaMeasure S)) ∧ MomentGaps (rate S h w) := by
  obtain ⟨r, _, p, d⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose B b z diam _ using fun n => exists_smooth_short (p n)
  have l := tiny_limit hs hw B b z
    (squeeze_zero (fun _ => Metric.diam_nonneg) (fun n => (diam n).le) d)
  exact ⟨fun ρ => (l ρ).1, momentGaps_limit (fun n => tiny_res hs (b n)) (fun ρ => (l ρ).2)⟩

variable [CompactSpace G]

omit [IsTopologicalGroup G] in
lemma integral_gap (μ : Measure G) [IsProbabilityMeasure μ] (ρ : UDual G) :
    (∫ g, gap ρ g ∂μ) = 1 - (charMoment μ ρ).re := by
  have i : Integrable (fun g => (nchar ρ g).re) μ :=
    (Complex.continuous_re.comp (nchar_continuous ρ)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change (∫ g, 1 - (nchar ρ g).re ∂μ) = _
  rw [integral_sub (integrable_const _) i, integral_nchar_re]
  simp

/- Pass to a single sequence via `momentGaps_limit` (scaled resolvents). -/
lemma gap_sequence (hs : IsSpectrum S h) (hw : HasResidualLaw S h w) :
    (∀ ρ, Integrable (defect w ρ) (betaMeasure S)) ∧
      ∃ σ : ℕ → Measure G, (∀ n, IsFiniteMeasure (σ n)) ∧
        (∀ n, IsCentralMeasure (σ n)) ∧
        ∀ ρ, Tendsto (fun n => ∫ g, gap ρ g ∂σ n) atTop (𝓝 (rate S h w ρ / 2)) := by
  obtain ⟨i, μ, c, p, t⟩ := gap_limit hs hw
  have : ∀ n, IsProbabilityMeasure (μ n) := fun n => (p n).2.1
  refine ⟨i, fun n => (c n / 2).toNNReal • μ n, fun _ => inferInstance, ?_, ?_⟩
  · intro n
    rw [isCentralMeasure_iff]
    intro k
    rw [Measure.map_smul _ (by fun_prop), (p n).2.2.1.map_eq]
  · intro ρ
    refine ((t ρ).div_const 2).congr (fun n => ?_)
    rw [integral_smul_nnreal_measure, integral_gap, NNReal.smul_def, smul_eq_mul,
      Real.coe_toNNReal _ (div_nonneg (p n).1 (by norm_num))]
    ring

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Wave
