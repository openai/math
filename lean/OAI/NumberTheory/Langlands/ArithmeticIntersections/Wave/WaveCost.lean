module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveSpec
import OAI.NumberTheory.Langlands.JumpBasic
import OAI.NumberTheory.Langlands.EnergyLimit
import OAI.Analysis.Langlands.SignalDensity
import OAI.Analysis.Langlands.ConvApprox
import OAI.Analysis.Langlands.Conv
import OAI.LieTheory.Langlands.Bump
import OAI.LieTheory.Langlands.Conv
import OAI.NumberTheory.Langlands.Distribution
import OAI.NumberTheory.Langlands.LieAlg.LieProd
import Mathlib.Analysis.Convex.Integral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Wave.WaveWeighted
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Wave.WaveParseval
import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveForm

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Wave

open Analysis.Langlands LieTheory.Langlands

/-!
# Signal approximation with simultaneous jump and energy control
-/

section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsCompactLie G]
  [MeasurableSpace G] [BorelSpace G]

open scoped Pointwise
open Function TimeGroup
variable {F : TimeGroup G → ℝ}

private structure Blurs (m : ℕ → Measure (TimeGroup G)) : Prop where
  prob n : IsProbabilityMeasure (m n)
  compact : ∃ K, IsCompact K ∧ ∀ n, m n Kᶜ = 0
  tail {U} : U ∈ 𝓝 (1 : TimeGroup G) → ∀ᶠ n in atTop, m n Uᶜ = 0
  test n {f : TimeGroup G → ℝ} : IsSignal f → IsGroupTest (measConv (m n) f)

private lemma blurs : ∃ m : ℕ → Measure (TimeGroup G), Blurs m := by
  obtain ⟨K, hK, h1⟩ := exists_compact_mem_nhds (1 : TimeGroup G)
  obtain ⟨s, hs⟩ := (𝓝 (1 : TimeGroup G)).exists_antitone_basis
  choose f fs fc ft fp fi using fun n =>
    exists_smooth_nonneg_integral_one (kappa G) (inter_mem (hs.mem n) h1)
  have hf n : IsGroupTest (f n) := ⟨fs n, fc n⟩

  let m n := densityMeasure (kappa G) (f n)
  have hp n : IsProbabilityMeasure (m n) :=
    ⟨by rw [densityMeasure_univ (hf n).isSignal.integrable (fp n), fi]; simp⟩
  have h n {U} (hU : s n ∩ K ⊆ U) : m n Uᶜ = 0 :=
    (ae_densityMeasure_mem_support (kappa G) (hf n).continuous.measurable).mono
      (fun _ hx => hU (ft n (subset_tsupport _ hx)))
  refine ⟨m, hp, ⟨K, hK, fun n => h n inter_subset_right⟩, ?_, ?_⟩
  · intro U hU
    obtain ⟨n, hn⟩ := hs.mem_iff.mp hU
    exact (eventually_ge_atTop n).mono fun i hi =>
      h i (inter_subset_left.trans ((hs.antitone hi).trans hn))
  · intro n g hg
    rw [measConv_densityMeasure (hf n).continuous.measurable (fp n)]
    exact ⟨(fs n).mulConv_left (fc n) hg.integrable.locallyIntegrable,
      ((hf n).isSignal.mulConv hg).hasCompactSupport⟩

variable {m : ℕ → Measure (TimeGroup G)}

omit [BorelSpace G] in
private lemma Blurs.box (hm : Blurs m) (hf : IsSignal F) :
    ∃ K, IsCompact K ∧ support F ⊆ K ∧ ∀ n, support (measConv (m n) F) ⊆ K := by
  obtain ⟨K, hK, h⟩ := hm.compact
  refine ⟨_, hf.hasCompactSupport.union (hK.mul hf.hasCompactSupport),
    (subset_tsupport F).trans subset_union_left, fun n => ?_⟩
  exact (support_measConv (h n) F).trans ((mul_subset_mul_left
    (subset_tsupport F)).trans subset_union_right)

private lemma Blurs.L1 (hm : Blurs m) (hf : IsSignal F) :
    Tendsto (fun n => ∫ x, ‖measConv (m n) F x - F x‖ ∂kappa G) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ h => Eventually.of_forall fun n =>
    h.trans_le (integral_nonneg fun _ => norm_nonneg _), fun ε hε => ?_⟩
  obtain ⟨U, hU, h⟩ := exists_nhds_one_integral_norm_measConv_sub_le (μ := kappa G) hf
    (half_pos hε)
  exact (hm.tail hU).mono fun n hn => (h _ (hm.prob n) hn).trans_lt (half_lt_self hε)

private lemma Blurs.lip (hm : Blurs m) (hf : IsSignal F)
    (g : TimeGroup G → ℝ) (gn : ℕ → TimeGroup G → ℝ)
    (hg : IsSignal g) (hgn : ∀ n, IsSignal (gn n))
    (C : ℝ) (h : ∀ n x, ‖gn n x - g x‖ ≤ C * ‖measConv (m n) F x - F x‖) :
    Tendsto (fun n => ∫ x, gn n x ∂kappa G) atTop (𝓝 (∫ x, g x ∂kappa G)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht := (hm.L1 hf).const_mul C
  rw [mul_zero] at ht
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
  rw [← integral_sub (hgn n).integrable hg.integrable, ← integral_const_mul]
  exact norm_integral_le_of_norm_le
    ((((hm.test n hf).isSignal.sub hf).integrable.norm).const_mul C)
    (ae_of_all _ (h n))

private lemma Blurs.test_limit (hm : Blurs m) (hf : IsSignal F)
    {w : TimeGroup G → ℝ} (hw : Continuous w) :
    Tendsto (fun n => ∫ x, measConv (m n) F x * w x ∂kappa G) atTop
      (𝓝 (∫ x, F x * w x ∂kappa G)) := by
  obtain ⟨K, hK, h, h'⟩ := hm.box hf
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hw.continuousOn
  refine hm.lip hf _ _ (hf.mul_continuous hw)
    (fun n => (hm.test n hf).isSignal.mul_continuous hw) C (fun n x => ?_)
  simp only [← sub_mul, norm_mul]
  by_cases hx : x ∈ K
  · rw [mul_comm]
    gcongr
    exact hC x hx
  · simp [show F x = 0 from not_not.mp fun hn => hx (h hn),
      show measConv (m n) F x = 0 from not_not.mp fun hn => hx (h' n hn)]

omit [Group G] [IsCompactLie G] [BorelSpace G] in
private lemma sq_sig (hf : IsSignal F) : IsSignal (fun x => F x ^ 2) := by
  simp only [sq]
  exact hf.mul hf

private lemma Blurs.sq_limit (hm : Blurs m) (hf : IsSignal F) :
    Tendsto (fun n => ∫ x, measConv (m n) F x ^ 2 ∂kappa G) atTop
      (𝓝 (∫ x, F x ^ 2 ∂kappa G)) := by
  obtain ⟨C, hC⟩ := hf.bdd
  refine hm.lip hf _ _ (sq_sig hf) (fun n => sq_sig (hm.test n hf).isSignal)
    (C + C) (fun n x => ?_)
  have := hm.prob n
  rw [sq_sub_sq, norm_mul]

  gcongr
  exact (norm_add_le ..).trans (add_le_add (by simpa using norm_measConv_le (ν := m n) hC x)
    (hC x))

private lemma Blurs.sq_le (hm : Blurs m) (hf : IsSignal F) (n) :
    (∫ x, measConv (m n) F x ^ 2 ∂kappa G) ≤ (∫ x, F x ^ 2 ∂kappa G) := by
  have := hm.prob n
  calc
    _ ≤ ∫ x, measConv (m n) (fun y => F y ^ 2) x ∂kappa G := by
      refine integral_mono (sq_sig (hm.test n hf).isSignal).integrable
        (hm.test n (sq_sig hf)).isSignal.integrable (fun x => ?_)
      have hc : ConvexOn ℝ univ (fun x : ℝ => x ^ 2) := even_two.convexOn_pow
      exact hc.map_integral_le (by fun_prop) isClosed_univ
        (ae_of_all _ (fun _ => trivial)) (hf.integrable_measConv x)
        ((sq_sig hf).integrable_measConv x)
    _ = _ := by rw [integral_measConv (sq_sig hf)]; simp

private lemma Blurs.jumps (hm : Blurs m) (hf : IsSignal F) (z) :
    Tendsto (fun n => jump (measConv (m n) F) z) atTop (𝓝 (jump F z)) ∧
    ∀ n, jump (measConv (m n) F) z ≤ jump F z := by
  let d x := F (x * z) - F x
  have hd : IsSignal d := (hf.comp_homeomorph (Homeomorph.mulRight z)).sub hf
  have e n : jump (measConv (m n) F) z = ∫ x, measConv (m n) d x ^ 2 ∂kappa G := by
    have := hm.prob n
    unfold jump
    congr 1
    ext x
    simp only [measConv_apply, d, mul_assoc]
    rw [integral_sub (hf.integrable_measConv _) (hf.integrable_measConv _)]
  simp_rw [e]
  exact ⟨hm.sq_limit hd, hm.sq_le hd⟩

/- Left convolution smoothing. Preserves bound on jumps at each point and
gives spectral energy convergence (contraction plus semicontinuity). -/
lemma smooth_approx (S : Set Nat.Primes) (h : Nat.Primes → Measure G) (hf : IsSignal F)
    (T : ℝ) :
    ∃ (g : ℕ → TimeGroup G → ℝ) (R : ℝ), T ≤ R ∧
      (∀ n, IsGroupTest (g n) ∧ SpanLE (g n) R) ∧
      (∀ z, Tendsto (fun n => jump (g n) z) atTop (𝓝 (jump F z)) ∧
        ∀ n, jump (g n) z ≤ jump F z) ∧
      Tendsto (fun n => corr (g n) (g n) 1) atTop (𝓝 (corr F F 1)) ∧
      Tendsto (fun n => poleCost (g n)) atTop (𝓝 (poleCost F)) ∧
      Tendsto (fun n => modeEnergy S h (g n)) atTop (𝓝 (modeEnergy S h F)) := by
  obtain ⟨m, hm⟩ := blurs (G := G)
  obtain ⟨K, hK, _, hd⟩ := hm.box hf
  obtain ⟨U, _, hu⟩ := exists_window hK
  refine ⟨_, max T (U + U), le_max_left _ _, fun n => ⟨hm.test n hf,
      fun _ hx _ hy => (spanLE_of_support ((hd n).trans hu) _ hx _ hy).trans
        (le_max_right _ _)⟩, hm.jumps hf, ?_, ?_, ?_⟩
  · simp_rw [corr_one]
    exact hm.sq_limit hf
  · exact (hm.test_limit hf (by fun_prop)).mul (hm.test_limit hf (by fun_prop))
  · have hi : Integrable (fun z => (F z : ℂ)) (kappa G) :=
      (hf.map Complex.continuous_ofReal Complex.ofReal_zero).integrable
    refine tendsto_of_le_liminf_of_limsup_le ?_ ?_

    · refine spectralEnergy_lsc _ (fun n => (hm.test n hf).ofReal.isSignal.integrable)
        hi ?_
      simp_rw [← Complex.ofReal_sub, Complex.norm_real]
      exact hm.L1 hf
    · refine limsup_le_of_le ?_ (Eventually.of_forall fun n => ?_)
      · isBoundedDefault
      have := hm.prob n
      unfold modeEnergy
      rw [show (fun z => ((measConv (m n) F z : ℝ) : ℂ)) = measConv (m n) (fun z => (F z : ℂ))
        by ext; simp [measConv_apply, integral_complex_ofReal]]
      simpa using spectralEnergy_measConv_le (modeMeasure S h) (m n) hi

end

/-!
# Wave cost laws
-/

public section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsCompactLie G]
  [MeasurableSpace G] [BorelSpace G]

open TimeGroup
variable {S : Set Nat.Primes} {h : Nat.Primes → Measure G} {W : LieWave G}
  {F : TimeGroup G → ℝ} {b : ℝ → ℝ} {T : ℝ}

open scoped ENNReal
open ENNReal (ofReal)

private lemma pass {En Jn : ℕ → ℝ≥0∞} {E J : ℝ≥0∞} {cn : ℕ → ℝ} {c : ℝ}
    (he : Tendsto En atTop (𝓝 E)) (hj : Tendsto Jn atTop (𝓝 J))
    (hc : Tendsto cn atTop (𝓝 c))
    (h : ∀ n, En n ≠ ⊤ ∧ Jn n ≠ ⊤ ∧ (En n).toReal = cn n + (Jn n).toReal / 4) :
    (E ≠ ⊤ ↔ J ≠ ⊤) ∧ (E ≠ ⊤ → E.toReal = c + J.toReal / 4) := by
  have e (hE : E ≠ ⊤) : Tendsto (fun n => (En n).toReal) atTop (𝓝 E.toReal) :=
    (ENNReal.tendsto_toReal hE).comp he
  have j (hJ : J ≠ ⊤) : Tendsto (fun n => (Jn n).toReal) atTop (𝓝 J.toReal) :=
    (ENNReal.tendsto_toReal hJ).comp hj
  have f (hE : E ≠ ⊤) : J ≠ ⊤ := by
    have hx : J = ofReal (4 * (E.toReal - c)) := by
      apply tendsto_nhds_unique hj
      refine (ENNReal.tendsto_ofReal (((e hE).sub hc).const_mul
        4)).congr fun n => ?_
      rw [(h n).2.2, show 4 * (_ - _) = (Jn n).toReal by ring,
        ENNReal.ofReal_toReal (h n).2.1]
    rw [hx]
    exact ENNReal.ofReal_ne_top

  refine ⟨⟨f, fun hJ => ?_⟩, fun hE => ?_⟩
  · have hx : E = ofReal (c + J.toReal / 4) := by
      apply tendsto_nhds_unique he
      refine (ENNReal.tendsto_ofReal (hc.add ((j hJ).div_const 4))).congr fun n => ?_
      rw [← (h n).2.2, ENNReal.ofReal_toReal (h n).1]
    rw [hx]
    exact ENNReal.ofReal_ne_top
  · exact tendsto_nhds_unique ((e hE).congr fun n => (h n).2.2)
      (hc.add ((j (f hE)).div_const 4))

/- Pass `weighted_smooth` to limit in absence of diffusion. Use cutoff large
enough even for approximations; jump integral converges (pointwise from below
and Fatou). Handles ∞ on both sides. If original span small, switch to sharp
window via `weighted_eq`. -/
private lemma pure_pair (hw : IsLieWave S h W) (hp : W.PureJump) (hf : IsSignal F)
    (ht : 0 < T) :
    (modeEnergy S h F ≠ ⊤ ↔ IntegrableOn (jump F) (window G T) W.Ω) ∧
    (SpanLE F T → modeEnergy S h F ≠ ⊤ →
      (modeEnergy S h F).toReal = poleCost F + jumpCoeff T * (∫ x, F x ^ 2 ∂kappa G) +
        (∫ z in window G T, jump F z ∂W.Ω) / 4) := by
  obtain ⟨g, R, hR, hg, hj, hc, ho, he⟩ := smooth_approx S h hf T
  obtain ⟨b, hb⟩ := exists_cut (ht.trans_le hR)
  let f u (z : TimeGroup G) := mask b z * jump u z
  let J u := ∫⁻ z, ofReal (f u z) ∂W.Ω
  have hcst := ho.sub (hc.const_mul (W.Lreal (mask b) / 2))
  have hm {u} (hu : IsSignal u) : Measurable (f u) :=
    ((hb.smooth.continuous.comp (by fun_prop)).mul (continuous_jump hu)).measurable
  have fn (u) : 0 ≤ᵐ[W.Ω] f u :=
    ae_of_all _ fun z => mul_nonneg (hb.nonneg _) (jump_nonneg _ _)
  have ji {u} (hu : IsSignal u) : J u ≠ ⊤ ↔ Integrable (f u) W.Ω := by
    rw [← lt_top_iff_ne_top, ← hasFiniteIntegral_iff_ofReal (fn u)]
    exact ⟨fun h => ⟨(hm hu).aestronglyMeasurable, h⟩, fun h => h.2⟩

  have jr {u} (hu : IsSignal u) : (J u).toReal = ∫ z, f u z ∂W.Ω :=
    (integral_eq_lintegral_of_nonneg_ae (fn u) (hm hu).aestronglyMeasurable).symm
  have sig n := (hg n).1.isSignal
  have tj : Tendsto (fun n => J (g n)) atTop (𝓝 (J F)) := by
    refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
    · refine le_trans ?_ (lintegral_liminf_le (fun n => (hm (sig n)).ennreal_ofReal))
      exact lintegral_mono fun z => (ENNReal.tendsto_ofReal ((hj z).1.const_mul
        (mask b z))).liminf_eq.ge
    · refine limsup_le_of_le ?_ (Eventually.of_forall fun n =>
        lintegral_mono fun z => ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left ((hj z).2 n) (hb.nonneg _)))
      isBoundedDefault
  obtain ⟨ef, eq⟩ := pass he tj hcst (fun n => by
    obtain ⟨i, e⟩ := weighted_smooth hw (hg n).1 hb (hg n).2
    refine ⟨(parseval hw (hg n).1).1, (ji (sig n)).mpr i, ?_⟩
    rw [hp.diff_eq_zero, zero_div, sub_zero] at e
    rw [jr (sig n)]
    exact e)
  have ef' := ef.trans (ji hf)
  refine ⟨ef'.trans (weighted_integrable_iff hw hf (hb.shrink ht hR)),
    fun hs he => (eq he).trans ?_⟩
  rw [jr hf]
  exact weighted_eq hw hf (hb.shrink ht hR) hs (ef'.mp he)

private lemma pure_jump (hw : IsLieWave S h W) (hp : W.PureJump) :
    HasJumpFormula (modeEnergy S h) W.Ω where
  finite_iff ht hf := (pure_pair hw hp hf ht).1
  eq ht hf := (pure_pair hw hp hf ht).2

theorem cost (hw : IsLieWave S h W) : HasWaveCost (modeEnergy S h) W where
  finite hf := (parseval hw hf).1
  eq hf := (parseval hw hf).2
  jump_eq ht hf hs := by
    obtain ⟨b, hb⟩ := exists_cut ht
    obtain ⟨i, e⟩ := weighted_smooth hw hf hb hs
    refine ⟨(weighted_integrable_iff hw hf.isSignal hb).mp i, ?_⟩
    rw [e, weighted_eq hw hf.isSignal hb hs i]
  disjoint := disjoint hw
  pureJump := pure_jump hw
  pureJump_disjoint hp := by
    have : W.Ω.IsInvInvariant := ⟨hw.map_inv_eq⟩
    intro F H
    exact (pure_jump hw hp).disjoint

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Wave
