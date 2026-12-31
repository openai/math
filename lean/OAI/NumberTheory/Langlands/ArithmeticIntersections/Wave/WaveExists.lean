module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveDefs
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Spectrum
import OAI.NumberTheory.Langlands.TimeGroup
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Wave.WaveMaker
import OAI.NumberTheory.Langlands.ArithmeticIntersections.FullLaw
import OAI.NumberTheory.Langlands.Beta
import OAI.NumberTheory.Langlands.PrimeMeasure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Wave.WaveShort
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModeWave
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModePositive
import OAI.NumberTheory.Langlands.ShortGap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Wave.WaveChar
import OAI.NumberTheory.Langlands.Distribution
import OAI.NumberTheory.Langlands.URep.URepBasic
import OAI.NumberTheory.Langlands.UDual.Schur
import OAI.NumberTheory.Langlands.LieAlg.LieProd
import OAI.NumberTheory.Langlands.InvertsTest

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Wave

open MeasureTheory.Langlands

/-! Joint measure from kernel, in time × group coordinates. -/

section

variable {G : Type*} [MeasurableSpace G]

open ProbabilityTheory

def joint (w : Kernel ℝ G) (μ : Measure ℝ) : Measure (TimeGroup G) :=
  μ.compProd w

variable {μ : Measure ℝ} [SFinite μ] {w : Kernel ℝ G} [IsMarkovKernel w]

lemma joint_time (μ : Measure ℝ) [SFinite μ] (w : Kernel ℝ G) [IsMarkovKernel w] :
    (joint w μ).map (fun z => z.1.toAdd) = μ :=
  Measure.fst_compProd μ w

lemma joint_add (μ ν : Measure ℝ) [SFinite μ] [SFinite ν] (w : Kernel ℝ G) :
    joint w (μ + ν) = joint w μ + joint w ν :=
  Measure.compProd_add_left _ _ _

lemma joint_apply {s : Set (TimeGroup G)} (m : MeasurableSet s) :
    joint w μ s = ∫⁻ x, w x {g | (.ofAdd x, g) ∈ s} ∂μ :=
  Measure.compProd_apply m

lemma joint_integral {f : TimeGroup G → ℂ} (hi : Integrable f (joint w μ)) :
    (∫ z, f z ∂joint w μ) = ∫ x, ∫ g, f (.ofAdd x, g) ∂w x ∂μ :=
  Measure.integral_compProd hi

set_option backward.isDefEq.respectTransparency.types false in
lemma joint_integrable {f : TimeGroup G → ℝ} (m : Measurable f)
    (p : ∀ z, 0 ≤ f z)
    (i : ∀ x, Integrable (fun g => f (.ofAdd x, g)) (w x))
    (h : Integrable (fun x => ∫ g, f (.ofAdd x, g) ∂w x) μ) :
    Integrable f (joint w μ) := by
  refine (Measure.integrable_compProd_iff (κ := w) (μ := μ) m.aestronglyMeasurable).mpr
    ⟨.of_forall i, ?_⟩
  simpa only [Real.norm_of_nonneg (p _)] using! h

lemma joint_pos (p : ∀ᵐ x ∂μ, 0 < x) : ∀ᵐ z ∂joint w μ, 0 < z.1.toAdd := by
  apply ae_of_ae_map (show Measurable (fun z : TimeGroup G => z.1.toAdd)
    from measurable_fst).aemeasurable
  rwa [joint_time]

lemma joint_atom (t : ℝ) :
    (joint w μ).restrict {z | z.1.toAdd = t} =
      μ {t} • (w t).map (fun g => (.ofAdd t, g)) := by
  classical
  ext s hs
  have m : MeasurableSet {z : TimeGroup G | z.1.toAdd = t} :=
    measurable_fst (measurableSet_singleton (Multiplicative.ofAdd t))
  rw [Measure.restrict_apply hs, joint_apply (hs.inter m), Measure.smul_apply,
    Measure.map_apply (by fun_prop) hs]
  let F (x : ℝ) := w x {g | (.ofAdd x, g) ∈ s}
  calc
    _ = ∫⁻ x, ({t} : Set ℝ).indicator F x ∂μ := lintegral_congr (fun x => by
      by_cases e : x = t <;> simp [e, F])
    _ = _ := by
      rw [lintegral_indicator (measurableSet_singleton _), lintegral_singleton]
      exact mul_comm _ _

lemma joint_finite [TopologicalSpace G] [IsFiniteMeasureOnCompacts μ] :
    IsFiniteMeasureOnCompacts (joint w μ) := by
  constructor
  intro K hk
  have c : Continuous (fun z : TimeGroup G => z.1.toAdd) := continuous_fst
  apply lt_of_le_of_lt (measure_mono (subset_preimage_image _ _))
    (show joint w μ ((fun z => z.1.toAdd) ⁻¹' ((fun z => z.1.toAdd) '' K)) < ⊤ from ?_)
  rw [← Measure.map_apply (show Measurable (fun z : TimeGroup G => z.1.toAdd)
    from measurable_fst) (hk.image c).measurableSet, joint_time]
  exact (hk.image c).measure_lt_top

lemma joint_central [Group G] [MeasurableMul₂ G] (hc : ∀ t, IsCentralMeasure (w t)) :
    IsCentralMeasure (joint w μ) := by
  intro k
  have e (z) : k * z * k⁻¹ = (z.1, k.2 * z.2 * k.2⁻¹) := by ext <;> simp
  have m : Measurable (fun z => k * z * k⁻¹) := by simp_rw [e]; fun_prop
  rw [mapOrZero_eq_map m.aemeasurable]
  ext s hs
  rw [Measure.map_apply m hs, joint_apply (m hs), joint_apply hs]
  apply lintegral_congr
  intro t
  conv => rhs; rw [← (hc t).map_eq k.2]
  have i : Measurable (fun g : G => (Multiplicative.ofAdd t, g)) := by fun_prop
  rw [Measure.map_apply (by fun_prop) (show MeasurableSet {g | (.ofAdd t, g) ∈ s} from i hs)]
  congr 1
  ext
  simp [e]

end

/-! Positive time marginal of the wave form. -/

section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsCompactLie G]
  [MeasurableSpace G] [BorelSpace G]

open ProbabilityTheory
variable {S : Set Nat.Primes} {h : Nat.Primes → Measure G} {w : Kernel ℝ G}

private lemma restrict_pos [IsMarkovKernel w] (τ : Measure G) :
    (sym (joint w (betaMeasure univ) + onSlice τ)).restrict {z | 0 < z.1.toAdd} =
      joint w (betaMeasure univ) := by
  let P := {z : TimeGroup G | 0 < z.1.toAdd}
  let μ := joint w (betaMeasure univ)
  have m : Measurable (fun z : TimeGroup G => z.1.toAdd) := measurable_fst
  have mp : MeasurableSet P := m measurableSet_Ioi
  have hp : ∀ᵐ z ∂μ, 0 < z.1.toAdd := joint_pos (betaMeasure_ae_pos _)
  have ms : Measurable (fun g : G => ((1, g) : TimeGroup G)) := by fun_prop
  have z : onSlice τ P = 0 := by
    rw [onSlice, Measure.map_apply ms mp]; simp [P, preimage]
  have invz : ((μ + onSlice τ).map (·⁻¹)) P = 0 := by
    rw [Measure.map_apply measurable_inv mp, Measure.add_apply, onSlice,
      Measure.map_apply ms (measurable_inv mp)]
    have h1 : μ ((·⁻¹) ⁻¹' P) = 0 := by
      rw [← compl_mem_ae_iff]
      filter_upwards [hp] with z hz
      simpa [P] using hz.le
    rw [h1]
    simp [P, preimage]
  change (sym (μ + onSlice τ)).restrict P = μ
  rw [sym_eq_add_map, Measure.restrict_add, Measure.restrict_add, Measure.restrict_eq_zero.mpr invz,
    Measure.restrict_eq_zero.mpr z, add_zero, add_zero]
  exact Measure.restrict_eq_self_of_ae_mem hp

lemma marginal_prime (hw : HasFullLaw S h w) {Ω : Measure (TimeGroup G)} {τ : Measure G}
    (e : Ω = sym (joint w (primeMeasure Sᶜ) + joint w (betaMeasure S) + onSlice τ)) :
    (Ω.map (fun z => z.1.toAdd)).restrict (Ioi 0) = betaMeasure univ ∧
      ∀ q : Nat.Primes × ℕ+, q.1 ∉ S →
        Ω.restrict {z | z.1.toAdd = primeTime q} =
          ENNReal.ofReal (primeWeight q) • (h q.1).map
            (fun g => (Multiplicative.ofAdd (primeTime q), g ^ q.2.val)) := by
  have := hw.prob
  rw [add_comm (joint w (primeMeasure _)), ← joint_add, betaMeasure_add_prime_compl] at e
  subst Ω
  have m : Measurable (fun z : TimeGroup G => z.1.toAdd) := measurable_fst
  constructor
  · rw [Measure.restrict_map m measurableSet_Ioi]
    exact (congrArg (Measure.map _) (restrict_pos _)).trans (joint_time _ _)
  · intro q hq
    have s : {z : TimeGroup G | z.1.toAdd = primeTime q} ⊆ {z | 0 < z.1.toAdd} :=
      fun _ hz => (primeTime_pos q).trans_eq (Eq.symm hz)
    rw [← Measure.restrict_restrict_of_subset s, restrict_pos, joint_atom, betaMeasure_singleton,
      primeMeasure_primeTime_of_mem (mem_univ _), hw.atPrime q hq,
      mapOrZero_eq_map (continuous_pow _).measurable.aemeasurable,
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl

end

/-! Identifying the approximating wave limit on character tests. -/

section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsCompactLie G]
  [MeasurableSpace G] [BorelSpace G]

open ProbabilityTheory
variable {S : Set Nat.Primes} {h : Nat.Primes → Measure G} {w : Kernel ℝ G}

variable (ρ : UDual G) {f : ℝ → ℂ}

private def prodTest (ρ : UDual G) (f : ℝ → ℂ) (z : TimeGroup G) :=
  f z.1.toAdd * ρ.char z.2

omit [IsCompactLie G] [MeasurableSpace G] [BorelSpace G] in
private lemma prod_one : prodTest ρ f 1 = f 0 * ρ.dim :=
  congrArg _ (ρ.urep.char_one)

private lemma pair_int [IsMarkovKernel w] (x : ℝ) (c : ℂ) :
    (∫ g, prodTest ρ f (.ofAdd x, g) + prodTest ρ f ((.ofAdd x, g)⁻¹) - c ∂w x) =
      ρ.dim * (f x * charMoment (w x) ρ + f (-x) * conj (charMoment (w x) ρ)) - c := by
  have i : Integrable ρ.char (w x) :=
    ρ.urep.continuous_char.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change (∫ g, f x * ρ.char g + f (-x) * ρ.char g⁻¹ - c ∂w x) = _
  simp_rw [show ∀ g, ρ.char g⁻¹ = conj (ρ.char g) from ρ.urep.char_inv]
  have j : Integrable (fun g => conj (ρ.char g)) (w x) :=
    (Complex.continuous_conj.comp ρ.urep.continuous_char).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_sub (by exact (i.const_mul _).add (j.const_mul _)) (integrable_const _),
    integral_add (i.const_mul _) (j.const_mul _),
    integral_const_mul, integral_const_mul, integral_conj, integral_const,
    charMoment, map_div₀, map_natCast]
  rw [probReal_univ, one_smul]
  have h : (ρ.dim : ℂ) ≠ 0 := by exact_mod_cast ρ.dim_pos.ne'
  field_simp

private lemma ord_formula [IsMarkovKernel w] (r : ℝ)
    (hp : IsGroupTest (prodTest ρ f)) :
    ord (joint w (primeMeasure Sᶜ)) r (prodTest ρ f) =
      ρ.dim * (∫ x, f x * charMoment (w x) ρ + f (-x) * conj (charMoment (w x) ρ)
        ∂primeMeasure Sᶜ) - r * (f 0 * ρ.dim) := by
  have : IsFiniteMeasureOnCompacts (joint w (primeMeasure Sᶜ)) := joint_finite
  have t := hp.add hp.comp_inv
  rw [ord_eq r hp, prod_one, joint_integral, ← integral_const_mul]
  · congr 1
    apply integral_congr_ae
    exact .of_forall fun x => by simpa using (pair_int (w := w) (f := f) ρ x 0)
  · exact t.continuous.integrable_of_hasCompactSupport t.hasCompactSupport

private lemma reg_formula [IsMarkovKernel w] (hs : IsSparse S)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (id : Integrable (defect w ρ) (betaMeasure S))
    (i : Integrable (second (prodTest ρ f)) (joint w (betaMeasure S))) :
    reg (joint w (betaMeasure S)) (prodTest ρ f) =
      ρ.dim * ((∫ x, (f x - f 0) * charMoment (w x) ρ ∂betaMeasure S) +
        (∫ x, (f (-x) - f 0) * conj (charMoment (w x) ρ) ∂betaMeasure S) -
        2 * f 0 * ↑(∫ x, defect w ρ x ∂betaMeasure S)) := by
  have i₁ := integrable_mul_charMoment
    ((inverts_test hf hc).integrable_sub hs.hasLogOsc) w ρ
  have t : Integrable (fun x => f (-x) - f 0) (betaMeasure S) := by
    simpa using (inverts_test (f := fun x => f (-x)) (by fun_prop)
      (hc.comp_homeomorph (Homeomorph.neg ℝ))).integrable_sub hs.hasLogOsc
  have i₂ := integrable_mul_conj_charMoment t w ρ
  rw [reg, joint_integral i, ← integral_add i₁ i₂, ← integral_complex_ofReal,
    ← integral_const_mul, ← integral_sub (by exact i₁.add i₂) (id.ofReal.const_mul _),
    ← integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  simp only [second, prod_one]
  rw [pair_int]
  rw [defect, Complex.ofReal_sub, Complex.ofReal_one, Complex.re_eq_add_conj]
  ring

omit [IsCompactLie G] [BorelSpace G] in
private lemma reg_slice_formula (σ : Measure G) :
    reg σ (fun g => prodTest ρ f (1, g)) =
      -(2 * ρ.dim * f 0) * ↑(∫ g, gap ρ g ∂σ) := by
  rw [reg, ← integral_complex_ofReal, ← integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun g => ?_
  change f 0 * ρ.char g + f 0 * ρ.char g⁻¹ - 2 * (f 0 * ρ.char 1) = _
  have d : ρ.char 1 = ρ.dim := ρ.urep.char_one
  have e : ρ.char g⁻¹ = conj (ρ.char g) := ρ.urep.char_inv _
  have h : (ρ.dim : ℂ) ≠ 0 := by exact_mod_cast ρ.dim_pos.ne'
  dsimp only
  rw [d, e, gap, Complex.ofReal_sub, Complex.ofReal_one, Complex.re_eq_add_conj,
    map_div₀, map_natCast]
  field_simp
  ring

/- On character tests, compute limit. Ordinary and regular terms by taking
conditional moments (`ord_formula` and `reg_formula`); slice test after
symmetrizing reduces directly to a gap (`reg_slice_formula`), and
`gap_sequence` gives the limit via hypothesis t. Combining these three yields
the RHS of `modeWave_formula`. -/
lemma identify (hs : IsSpectrum S h) (hw : HasFullLaw S h w)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (id : Integrable (defect w ρ) (betaMeasure S))
    (i : ∀ p, IsGroupTest p → Integrable (second p) (joint w (betaMeasure S)))
    {σ : ℕ → Measure G}
    (t : Tendsto (fun n => ∫ g, gap ρ g ∂σ n) atTop (𝓝 (rate S h w ρ / 2))) :
    let p := fun z : TimeGroup G => f z.1.toAdd * ρ.char z.2
    IsGroupTest p ∧ Tendsto (fun n =>
      ord (joint w (primeMeasure Sᶜ)) (modeResidual S h 1 0) p +
        reg (joint w (betaMeasure S)) p +
        reg (σ n) (fun g => p (1, g))) atTop (𝓝 (modeWave S h ρ f)) := by
  have hp : IsGroupTest (prodTest ρ f) := test_char ρ.urep hf hc
  have := hw.prob
  refine ⟨hp, ?_⟩
  have e : modeWave S h ρ f =
      ord (joint w (primeMeasure Sᶜ)) (modeResidual S h 1 0) (prodTest ρ f) +
        reg (joint w (betaMeasure S)) (prodTest ρ f) +
        -(2 * ρ.dim * f 0) * ↑(rate S h w ρ / 2 : ℝ) := by
    rw [hs.modeWave_formula hw ρ hf hc, ord_formula ρ _ hp,
      reg_formula ρ hs.sparse hf hc id (i _ hp), rate, debt]
    push_cast
    ring
  rw [e]
  apply Tendsto.add tendsto_const_nhds
  exact (t.ofReal.const_mul _).congr (fun n => (reg_slice_formula ρ (σ n)).symm)

end

/-! Existence of the wave. -/

public section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsCompactLie G]
  [MeasurableSpace G] [BorelSpace G]

open ProbabilityTheory
variable {S : Set Nat.Primes} {h : Nat.Primes → Measure G} {w : Kernel ℝ G}

private lemma reg_moment (F : Finset (UDual G)) [IsMarkovKernel w]
    (hs : IsSparse S) (i : ∀ ρ, Integrable (defect w ρ) (betaMeasure S)) :
    Integrable (extend (gaugeOf F)) (joint w (betaMeasure S)) := by
  have ig (ρ : UDual G) :
      Integrable (fun z => gap ρ z.2) (joint w (betaMeasure S)) := by
    refine joint_integrable ((continuous_gap _).measurable.comp measurable_snd)
      (fun _ => gap_nonneg _ _) (fun x =>
        (continuous_gap _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ?_
    simp only [integral_gap]
    exact i ρ
  have sq : Measurable (fun x : ℝ => x ^ 2) := by fun_prop
  have m : Measurable (fun z : TimeGroup G => z.1.toAdd) := measurable_fst
  have it : Integrable (fun z => z.1.toAdd ^ 2) (joint w (betaMeasure S)) := by
    apply (integrable_map_measure sq.aestronglyMeasurable m.aemeasurable).mp
    rw [joint_time]
    exact hs.integrable_beta_pow 1
  exact it.add (integrable_finsetSum _ (fun ρ _ => ig ρ))

omit [TopologicalSpace G] [IsCompactLie G] [BorelSpace G] in
private lemma joint_zero [IsMarkovKernel w] {ν : Measure ℝ} [SFinite ν]
    (p : ∀ᵐ x ∂ν, 0 < x) : joint w ν {1} = 0 := by
  rw [← compl_mem_ae_iff]
  filter_upwards [joint_pos (w := w) p] with z hz
  rintro rfl
  exact (lt_irrefl (0 : ℝ)) hz

/- Existence part of P1 wave:distribution. -/
theorem construction (hs : IsSpectrum S h) : IsLieWave S h (lieWave S h) := by
  obtain ⟨w, hw⟩ := hs.fullLaw
  have := hw.prob
  obtain ⟨F, ha⟩ := exists_gauge (G := G)
  obtain ⟨id, σ, fin, sc, t⟩ := gap_sequence hs hw.toHasResidualLaw
  have mi := reg_moment F hs.sparse id
  have si (n) : Integrable (gaugeOf F) (σ n) :=
    ha.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨B, b⟩ := (tendsto_finsetSum F (fun ρ _ => t ρ)).bddAbove_range
  have sb (n) : (∫ g, gaugeOf F g ∂σ n) ≤ B := by
    unfold gaugeOf
    rw [integral_finsetSum _ (fun ρ _ =>
      (continuous_gap ρ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    exact b (mem_range_self n)
  have : IsFiniteMeasureOnCompacts (joint w (primeMeasure Sᶜ)) := joint_finite
  obtain ⟨W, τ, fm, eq, tl⟩ := maker ha (Ultrafilter.of atTop) (modeResidual S h 1 0)
    (joint w (primeMeasure Sᶜ)) (joint_central hw.central) (joint_zero (primeMeasure_ae_pos _))
    _ (joint_central hw.central) mi (joint_zero (betaMeasure_ae_pos _))
    σ si sc B sb
  obtain ⟨margin, prime⟩ := marginal_prime hw eq
  refine Classical.epsilon_spec (p := IsLieWave S h) ⟨W, fm, hs, ?_, margin, fun q hq => ?_⟩
  case refine_2 =>
    rw [mapOrZero_eq_map (by fun_prop)]
    exact prime q hq
  intro ρ f hf hc
  obtain ⟨test, l⟩ := identify ρ hs hw hf hc (id ρ)
    (fun _ ht => ha.extend.integrable_second mi ht) (t ρ)
  exact tendsto_nhds_unique (tl _ test) (l.mono_left (Ultrafilter.of_le atTop))

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Wave
