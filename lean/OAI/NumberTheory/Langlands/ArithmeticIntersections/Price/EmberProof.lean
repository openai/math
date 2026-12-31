module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.EmberTheory.Ember
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TinyTheory.TinySpec
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraTrivial
import OAI.NumberTheory.Langlands.StepRegular
import OAI.NumberTheory.Langlands.StepOn.Calculus
import OAI.NumberTheory.Langlands.CorrDecay
import OAI.NumberTheory.Langlands.CorrVariation
import OAI.NumberTheory.Langlands.UnitDecay
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectralEnergy

/-!
# Step profiles with tiny energy via scalar step approximation

Unit smooth approximation via TinyTheory. Sample a smooth function
on a fine partition for the step approximation; variation bounded
using a monotone certificate. Thus uniform transform decay exponent one,
summable squared because of mode growth. Dominated convergence for the
energy and for the two integrals.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

open Analysis.Langlands

open _root_.MeasureTheory Multiplicative Filter Set
open scoped Topology ContDiff ENNReal NNReal Real

private structure GridSpec (a b δ : ℝ) (q : ℝ → ℝ) : Prop where
  step : Step q
  mono : Monotone q
  left {x} : x ≤ a → q x = a
  right {x} : b ≤ x → q x = b
  mem (x) : q x ∈ Icc a b
  close {x} : x ∈ Icc a b → |q x - x| ≤ δ

private lemma exists_grid {a b δ : ℝ} (hab : a < b) (hd : 0 < δ) :
    ∃ q, GridSpec a b δ q := by
  apply (StepOn.const ()).chain_small (P := fun l r => ∃ q, GridSpec l r δ q) hab hd
  · intro l r _ hl _ hh _
    refine ⟨fun x => if x ≤ l then l else r, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (Step.mem_Iic l).map (fun p => @ite _ p (Classical.propDecidable _) l r)
    · intro x y h
      dsimp
      split_ifs <;> linarith
    · intro x h; exact ite_eq_left h
    · intro x h; exact ite_eq_right (by linarith)
    · intro x; split <;> constructor <;> linarith
    · rintro x ⟨h₁,h₂⟩
      split <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rintro l m r _ hl hr _ ⟨q,hq⟩ ⟨t,ht⟩
    refine ⟨fun x => if x ≤ m then q x else t x, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (Step.mem_Iic m).piecewise hq.step.stepOn ht.step.stepOn
    · intro x y h
      dsimp
      split_ifs with h₁ h₂ h₂
      · exact hq.mono h
      · exact (hq.mem x).2.trans (ht.mem y).1
      · exact (h₁ (h.trans h₂)).elim
      · exact ht.mono h
    · intro x h; rw [ite_eq_left (h.trans hl.le), hq.left h]
    · intro x h; rw [ite_eq_right (not_le.mpr (hr.trans_le h)), ht.right h]
    · intro x; split
      · exact ⟨(hq.mem x).1, (hq.mem x).2.trans hr.le⟩
      · exact ⟨hl.le.trans (ht.mem x).1, (ht.mem x).2⟩
    · rintro x ⟨h₁,h₂⟩
      split
      · exact hq.close ⟨h₁, by assumption⟩
      · exact ht.close ⟨le_of_not_ge (by assumption), h₂⟩

private structure Sample (v : ℝ → ℝ) (u : ℕ → ℝ → ℝ) (R B C : ℝ) : Prop where
  step (n) : Step (u n)
  nonneg (n x) : 0 ≤ u n x
  bound (n x) : ‖u n x‖ ≤ C
  radius (n x) : u n x ≠ 0 → |x| ≤ R
  uniform : TendstoUniformly u v atTop
  shift (n t) : ∫ x, ‖(u n (x+t) : ℂ) - u n x‖ ≤ B * |t|

private lemma exists_sample {v : ℝ → ℝ} (h : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport v) (hp : ∀ x, 0 ≤ v x) :
    ∃ u R B C, Sample v u R B C := by
  obtain ⟨R',hr⟩ := Metric.isBounded_iff_subset_ball (0:ℝ) |>.mp hc.isBounded
  let R := max 1 R'
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have H (x) (hx : R ≤ |x|) : v x = 0 := by
    by_contra hx'
    exact hx.not_gt (lt_of_lt_of_le (by simpa using Metric.mem_ball.mp (hr (subset_closure hx'))) (le_max_right 1 R'))
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous h.continuous
  obtain ⟨L,hL⟩ := h.lipschitzWith_of_hasCompactSupport hc (by simp)
  let δ (n : ℕ) : ℝ := (n+1 : ℝ)⁻¹
  choose q hq using fun n => exists_grid (a := -R) (b := R) (δ := δ n)
    (by linarith) (by unfold δ; positivity)
  have Hz (n x) (hx : R ≤ |x|) : v (q n x) = 0 := by
    rcases le_abs.mp hx with hx|hx
    · rw [(hq n).right hx]; apply H _ (le_abs_self _)
    · rw [(hq n).left (by linarith)]; apply H _ (by simpa using le_abs_self R)
  refine ⟨fun n x => v (q n x), R, L * (2*R), C, fun n => (hq n).step.map _,
    fun _ _ => hp _, fun _ _ => hC _, fun n x hx => le_of_not_ge (hx ∘ Hz n x), ?_, ?_⟩
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have he : Tendsto (fun n => L * δ n) atTop (𝓝 (0 : ℝ)) := by
      simpa only [δ, mul_zero, one_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (L : ℝ))
    filter_upwards [he.eventually (gt_mem_nhds hε)] with n hn x
    by_cases hx : R ≤ |x|
    · simpa [Hz n x hx, H x hx]
    push Not at hx
    rw [dist_comm]
    exact (hL.dist_le_mul _ _).trans_lt (lt_of_le_of_lt (by
      rw [Real.dist_eq]
      gcongr
      exact (hq n).close (abs_le.mp hx.le)) hn)
  · intro n t
    apply shift_le_certificate (f := fun x => (v (q n x) : ℂ)) (v := fun x => L * (q n x + R))
    · intro x
      rcases (hq n).mem x with ⟨l,r⟩
      constructor
      · exact mul_nonneg L.coe_nonneg (by linarith)
      · gcongr; linarith
    · intro x y hxy
      rw [← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm_sub]
      apply (hL.dist_le_mul _ _).trans
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ((hq n).mono hxy))]
      exact le_of_eq (by ring)

variable {v : ℝ → ℝ} {u : ℕ → ℝ → ℝ} {R B C : ℝ}
  (h : Sample v u R B C)

include h

private lemma Sample.signal (n) : IsSignal (u n) :=
  ⟨(h.step n).measurable, HasCompactSupport.of_support_subset_isCompact
    isCompact_Icc (fun x hx => abs_le.mp (h.radius n x hx)), C, h.bound n⟩

private lemma Sample.integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {g : ℝ → E} (hg : Continuous g) :
    Tendsto (fun n => ∫ x, u n x • g x) atTop (𝓝 (∫ x, v x • g x)) := by
  apply tendsto_integral_of_dominated_convergence
    ((Icc (-R) R).indicator fun x => C * ‖g x‖)
  · intro n
    exact (h.step n).stronglyMeasurable.aestronglyMeasurable.smul
      hg.aestronglyMeasurable
  · exact (integrable_indicator_iff measurableSet_Icc).mpr
      ((continuous_const.mul hg.norm).continuousOn.integrableOn_compact isCompact_Icc)
  · intro n
    filter_upwards with x
    by_cases hx : x ∈ Icc (-R) R
    · rw [indicator_of_mem hx, norm_smul]
      gcongr
      exact h.bound n x
    · have : u n x = 0 := not_not.mp (fun hx' => hx (abs_le.mp (h.radius n x hx')))
      rw [this, indicator_of_notMem hx]
      simp
  · filter_upwards with x
    exact (h.uniform.tendsto_at x).smul tendsto_const_nhds

private lemma Sample.mass :
    Tendsto (fun n => ∫ x, u n x) atTop (𝓝 (∫ x, v x)) := by
  simpa using h.integral (g := fun _ => (1 : ℝ)) continuous_const

private def wavelet (v : ℝ → ℝ) (t : ℝ) : ℂ :=
  laplace (fun x => (v x : ℂ)) (1/2 + Complex.I * t)

private lemma Sample.decay (vm : (∫ x, v x) = 1) (μ : Measure ℝ)
    (growth : HasUnitBound μ (fun t => Real.log (2 + |t|))) :
    Tendsto (fun n => ∫⁻ t, ENNReal.ofReal (‖wavelet (u n) t‖ ^ 2) ∂μ) atTop
      (𝓝 (∫⁻ t, ENNReal.ofReal (‖wavelet v t‖ ^ 2) ∂μ)) := by
  let D := Real.exp (1/2 * R) * (2 + B * π)
  apply tendsto_lintegral_filter_of_dominated_convergence
    (fun t => ENNReal.ofReal ((D / (1+|t|)) ^ 2))
  · filter_upwards with n
    have := (h.signal n).measurable
    unfold wavelet laplace
    refine (Measurable.pow_const (Measurable.norm ?_) _).ennreal_ofReal
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    unfold Function.uncurry
    fun_prop
  · have hm := vm ▸ h.mass
    filter_upwards [hm.eventually (ge_mem_nhds (show (1:ℝ)<2 by norm_num))] with n hn
    filter_upwards with t
    apply ENNReal.ofReal_le_ofReal
    gcongr
    apply (norm_laplace_decay (h.signal n).integrable.ofReal
      (fun x hx => h.radius n x (by exact_mod_cast hx)) (h.shift n) _).trans
    norm_num [D, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h.nonneg n _)]
    gcongr
  · apply ne_of_lt
    apply Integrable.lintegral_lt_top
    have := (growth.integrable_neg_rpow_log (p := 2) (by norm_num)).const_mul (D ^ 2)
    apply this.congr
    filter_upwards with t
    rw [Real.rpow_neg (by positivity), Real.rpow_two, div_pow, div_eq_mul_inv]
  · filter_upwards with t
    apply ENNReal.tendsto_ofReal
    apply Tendsto.pow
    apply Tendsto.norm
    simpa only [wavelet, laplace, Complex.real_smul, smul_eq_mul, mul_comm] using
      h.integral (g := fun x => Complex.exp ((1/2 + Complex.I * t) * x)) (by fun_prop)

omit h

variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]

private def solo (v : ℝ → ℝ) : TimeGroup Gal(K/ℚ) → ℝ :=
  fun z => Real.exp (z.1.toAdd / 2) * v z.1.toAdd

private lemma solo_energy (hv : IsSignal v) :
    energy K (solo K v) = ENNReal.ofReal (1 / (4 * π)) *
      ∫⁻ t, ENNReal.ofReal (‖wavelet v t‖ ^ 2)
        ∂(modeMeasure (ramPrimes K) (frobLaw K) 1) := by
  let f := fun x => ((Real.exp (x / 2) * v x : ℝ) : ℂ)
  have hi : Integrable f := by
    apply Integrable.ofReal
    change Integrable ((fun x => Real.exp (x/2)) * v)
    rw [mul_comm]
    exact (hv.mul_continuous (g := fun x => Real.exp (x/2))
      (by fun_prop)).integrable (μ := volume)
  have eq : angFT f = wavelet v := by
    funext t
    unfold angFT wavelet laplace
    congr 1
    funext x
    dsimp [f]
    push_cast
    rw [add_mul, Complex.exp_add, show (1 / 2 : ℂ) * x = x / 2 by ring]
    ring
  simp only [energy]
  have cast : (fun z => (solo K v z : ℂ)) = (fun z => f z.1.toAdd) := rfl
  rw [cast, spectralEnergy_scalar _ hi, eq]

private lemma solo_energy_scale (a : ℝ) :
    energy K (a • solo K v) = ‖(a:ℂ)‖ₑ ^ 2 * energy K (solo K v) := by
  simp only [energy]
  rw [← spectralEnergy_smul]
  congr 1
  ext z
  simp

include h

private lemma Sample.energy_limit (hs : IsSpectrum (ramPrimes K) (frobLaw K))
    (hv : IsSignal v) (vm : (∫ x, v x) = 1) :
    Tendsto (fun n => energy K ((∫ x, u n x)⁻¹ • solo K (u n))) atTop
      (𝓝 (energy K (solo K v))) := by
  have m : Tendsto (fun n => ‖(((∫ x, u n x)⁻¹:ℝ):ℂ)‖ₑ ^ 2) atTop (𝓝 1) := by
    have hh := ENNReal.Tendsto.pow (n := 2) (((vm ▸ h.mass).inv₀ one_ne_zero).ofReal.enorm)
    simpa using hh
  have d : Tendsto (fun n => energy K (solo K (u n))) atTop
      (𝓝 (energy K (solo K v))) := by
    rw [solo_energy K hv]
    refine (ENNReal.Tendsto.const_mul (h.decay vm _ (hs.pair 1).growth)
      (.inr ENNReal.ofReal_ne_top)).congr' ?_
    filter_upwards with n
    exact (solo_energy K (h.signal n)).symm
  rw [show 𝓝 (energy K (solo K v)) = 𝓝 (1 * energy K (solo K v)) by simp]
  refine (ENNReal.Tendsto.mul m (.inl one_ne_zero) d
    (.inr ENNReal.one_ne_top)).congr' ?_
  filter_upwards with n
  exact (solo_energy_scale K _).symm

private lemma Sample.success (hs : IsSpectrum (ramPrimes K) (frobLaw K))
    (hv : IsSignal v) (vm : (∫ x, v x) = 1)
    (ve : (∫ x, Real.exp x * v x) = 1)
    {ε : ℝ} (he : 0 < ε)
    (tiny : energy K (solo K v) < ENNReal.ofReal ε) :
    ∃ f : Profile Gal(K/ℚ), f.Step ∧ f.mass = 1 ∧ f.moment ≤ 1 + ε ∧
      (∀ x g, v x - ε/2 ≤ f (ofAdd x, g)) ∧ energy K f.signal ≤ ENNReal.ofReal ε := by
  let m := fun n => (∫ x, u n x)⁻¹
  have tm : Tendsto (fun n => ∫ x, u n x) atTop (𝓝 1) := vm ▸ h.mass
  have mm : Tendsto m atTop (𝓝 1) := by simpa using tm.inv₀ one_ne_zero
  have e : Tendsto (fun n => m n * ∫ x, Real.exp x * u n x) atTop (𝓝 1) := by
    have tt := h.integral Real.continuous_exp
    simp_rw [smul_eq_mul, mul_comm _ (Real.exp _)] at tt
    rw [ve] at tt
    simpa using mm.mul tt
  have t : Tendsto (fun n => |1 - m n| * C) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := 1)).sub mm).abs.mul_const C
  obtain ⟨n, hmass, hmoment, hunif, hc, henergy⟩ :=
    ((tm.eventually (lt_mem_nhds zero_lt_one)).and
     ((e.eventually (ge_mem_nhds (show 1 < 1+ε by linarith))).and
     ((Metric.tendstoUniformly_iff.mp h.uniform (ε/4) (by positivity)).and
     ((t.eventually (gt_mem_nhds (show 0 < ε/4 by positivity))).and
     ((h.energy_limit K hs hv vm).eventually (ge_mem_nhds tiny)))))).exists
  change 0 < (∫ x, u n x) at hmass
  let f : Profile Gal(K/ℚ) :=
    { toFun := fun z => m n * u n z.1.toAdd
      nonneg := fun z => mul_nonneg (inv_nonneg.mpr hmass.le) (h.nonneg _ _)
      isSignal := by
        change IsSignal (m n • fun z : TimeGroup Gal(K/ℚ) => u n z.1.toAdd)
        apply IsSignal.const_smul
        refine ⟨(h.signal n).measurable.comp ?_, HasCompactSupport.of_support_subset_isCompact
          (((isCompact_Icc (a := -R) (b := R)).image (show Continuous (ofAdd : ℝ → _) from continuous_id)).prod
            isCompact_univ) ?_, C, fun z => h.bound n _⟩
        · exact measurable_fst
        · exact fun z hz => ⟨⟨_, abs_le.mp (h.radius n _ hz), rfl⟩, mem_univ _⟩ }
  have int (g : ℝ → ℝ) :
      (∫ z, m n * g z.1.toAdd ∂TimeGroup.kappa Gal(K/ℚ)) = m n * ∫ x, g x := by
    rw [integral_const_mul, TimeGroup.kappa, integral_fun_fst (fun x => g (toAdd x))]
    simp
    exact .inl rfl
  refine ⟨f, (h.step n).map (fun t _ => m n * t), (int _).trans (inv_mul_cancel₀ hmass.ne'),
    ?_, ?_, ?_⟩
  · apply le_trans (le_of_eq _) hmoment
    rw [← int (fun x => Real.exp x * u n x)]
    unfold Profile.moment
    apply integral_congr_ae
    filter_upwards with z
    exact mul_left_comm _ _ _
  · intro x g
    have h1 := abs_lt.mp (show |v x - u n x| < ε/4 from hunif x)
    have h2 : |(1 - m n) * u n x| < ε/4 := by
      rw [abs_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (h.bound n x) (abs_nonneg _)) hc
    change _ ≤ m n * u n x
    linarith [(abs_lt.mp h2).2]
  · apply le_trans (le_of_eq _) henergy
    congr 1
    ext z
    simp only [Profile.signal_apply, Pi.smul_apply, smul_eq_mul, f, solo]
    exact mul_left_comm _ (m n) _

omit h

public theorem emberTheory_of [TinyTheory.{0}] : EmberTheory where
  unit := by
    obtain ⟨ξ,hc,hp,hm,he,tiny⟩ := TinyTheory.unit.{0}
    refine ⟨ξ,hc,hp,hm,he, ?_⟩
    intro K _ _ _ hs s hcs ε hε
    obtain ⟨v,hv,ul,ev⟩ := tiny hs
    have ul' : TendstoUniformlyOn v ξ atTop s :=
      (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hcs).mp
        ul.tendstoLocallyUniformlyOn
    obtain ⟨n,low,small⟩ :=
      ((Metric.tendstoUniformlyOn_iff.mp ul' (ε/2) (by positivity)).and
       (ev.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε)))).exists
    obtain ⟨hd,hsupp,hn,vm,ve⟩ := hv n
    obtain ⟨u,R,B,C,h⟩ := exists_sample hd hsupp hn
    obtain ⟨f,a,b,c,hf,e⟩ := h.success K hs (.of_continuous hd.continuous hsupp) vm ve hε small
    refine ⟨f,a,b,c,fun x hx g => le_trans ?_ (hf x g), e⟩
    linarith [(abs_lt.mp (low x hx)).2]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
