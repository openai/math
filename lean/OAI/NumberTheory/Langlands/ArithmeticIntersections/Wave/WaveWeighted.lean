module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveSpec
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraTrivial
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScalarPair
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModePositive
import OAI.NumberTheory.Langlands.TimeGroup.Test
import OAI.NumberTheory.Langlands.LieAlg.LieProd
import OAI.NumberTheory.Langlands.Beta
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Wave.WaveParseval
import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveForm
import OAI.NumberTheory.Langlands.JumpBasic
import OAI.NumberTheory.Langlands.Distribution

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Wave

open Analysis.Langlands

/-!
# Scalar/time cutoff evaluation

For an even compact smooth time cutoff b equal to one on the closed window of radius T:

L(b) = - 2 jumpCoeff(T) + ∫ b outside the window dΩ.
-/

@[expose] public section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsCompactLie G]
  [MeasurableSpace G] [BorelSpace G]

structure Cut (b : ℝ → ℝ) (T : ℝ) : Prop where
  pos : 0 < T
  smooth : ContDiff ℝ ∞ b
  compact : HasCompactSupport b
  nonneg (x) : 0 ≤ b x
  even (x) : b (-x) = b x
  one {x} : |x| ≤ T → b x = 1

variable {b : ℝ → ℝ} {T : ℝ} {S : Set Nat.Primes} {h : Nat.Primes → Measure G}
  {W : LieWave G}

lemma exists_cut (hT : 0 < T) : ∃ b, Cut b T := by
  let b : ContDiffBump (0 : ℝ) := ⟨T, T + 1, hT, by linarith⟩
  refine ⟨b, hT, b.contDiff, b.hasCompactSupport, fun _ => b.nonneg, b.neg, ?_⟩
  intro x hx
  exact b.one_of_mem_closedBall (by simpa [b] using hx)

lemma Cut.shrink (hb : Cut b T) {t} (ht : 0 < t) (hle : t ≤ T) : Cut b t where
  pos := ht
  one hx := hb.one (hx.trans hle)
  __ := hb

lemma Cut.zero (hb : Cut b T) : b 0 = 1 :=
  hb.one (by simpa using hb.pos.le)

def mask (b : ℝ → ℝ) (z : TimeGroup G) : ℝ := b z.1.toAdd

omit [MeasurableSpace G] [BorelSpace G] in
lemma Cut.test (hb : Cut b T) : IsGroupTest (mask (G := G) b) :=
  TimeGroup.isGroupTest_time hb.smooth hb.compact

private lemma residual_zero (hs : IsSpectrum S h) :
    modeResidual S h 1 0 =
      2 * (digammaℝ (1 / 2)).re - 2 * (primeMeasure S).real univ := by
  rw [modeResidual_one S hs.prob, ← hs.scalar.eq_spectralResidual hs.sparse,
    scalarResidual_eq hs.sparse]
  simp

private lemma l_cut (hw : IsLieWave S h W) (hb : Cut b T) :
    W.Lreal (mask b) =
      2 * (∫ x, b x ∂primeMeasure Sᶜ) +
      2 * (∫ x, b x - 1 ∂betaMeasure S) - modeResidual S h 1 0 := by
  obtain ⟨w0, hw0⟩ := hw.spectrum.fullLaw
  have := hw0.prob
  have hm : ContDiff ℝ ∞ (fun x => (b x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hb.smooth
  have hc := hb.compact.comp_left Complex.ofReal_zero
  have e := hw.char 1 hm hc
  rw [hw.spectrum.modeWave_formula hw0 1 hm hc] at e
  simp only [UDual.char_one, Pi.one_apply, mul_one, UDual.dim_one, Nat.cast_one, one_mul,
    hb.even, hb.zero, charMoment_one, map_one, Complex.ofReal_one] at e
  unfold LieWave.Lreal mask
  rw [e]
  simp_rw [← two_mul, integral_const_mul,
    show ∀ x : ℝ, (↑x : ℂ) - 1 = (↑(x - 1) : ℂ) by simp, integral_complex_ofReal]
  norm_cast
  ring

private lemma int_p (hb : Cut b T) (S : Set Nat.Primes) :
    Integrable b (primeMeasure S) :=
  hb.smooth.continuous.integrable_of_hasCompactSupport hb.compact

private lemma arch_tail (hb : Cut b T) :
    IntegrableOn b (Ioi T) (archMeasure (1 / 2)) ∧
    Integrable (fun x => b x - 1) (archMeasure (1 / 2)) ∧
    (∫ x, b x - 1 ∂archMeasure (1 / 2)) =
      (∫ x in Ioi T, b x ∂archMeasure (1 / 2)) - (archMeasure (1 / 2)).real (Ioi T) := by
  have : IsFiniteMeasure ((archMeasure (1 / 2)).restrict (Ioi T)) :=
    ⟨by simpa using (measure_mono Ioi_subset_Ici_self).trans_lt
          (archMeasure_Ici_lt_top (by norm_num : (0 : ℝ) < 1 / 2) hb.pos)⟩
  have i : IntegrableOn b (Ioi T) (archMeasure (1 / 2)) :=
    hb.smooth.continuous.integrable_of_hasCompactSupport hb.compact
  have e : (Ioi T).indicator (fun x => b x - 1) =ᵐ[archMeasure (1 / 2)] (fun x => b x - 1) := by
    filter_upwards [archMeasure_ae_pos (1 / 2)] with x hx
    rw [indicator_apply]
    split
    · rfl
    · rename_i hn
      have := hb.one (x := x) (by simpa [abs_of_pos hx] using hn)
      simp [this]
  refine ⟨i, ((integrable_indicator_iff measurableSet_Ioi).mpr
    (i.sub (integrable_const _))).congr e, ?_⟩
  rw [← integral_congr_ae e, integral_indicator measurableSet_Ioi,
    integral_sub i (integrable_const _)]
  simp

private lemma p_tail (hb : Cut b T) :
    (∫ x, b x ∂primeMeasure univ) =
      (∫ x in Ioi T, b x ∂primeMeasure univ) + (primeMeasure univ).real (Ioc 0 T) := by
  rw [← integral_add_compl (measurableSet_Ioi (a := T)) (int_p hb _)]
  have e : ((Ioi T)ᶜ) =ᵐ[primeMeasure univ] Ioc 0 T :=
    (primeMeasure_ae_pos _).mono fun x hx =>
      propext (by change (¬T < x) ↔ (0 < x ∧ x ≤ T); simp [hx])
  refine congrArg (_ + ·) ((setIntegral_congr_set e).trans ?_)
  rw [setIntegral_congr_fun measurableSet_Ioc
    (show EqOn b (fun _ => 1) (Ioc 0 T) from fun x hx =>
      hb.one (by simpa [abs_of_pos hx.1] using hx.2))]
  simp

private lemma scalar_tail (hw : IsLieWave S h W) (hb : Cut b T) :
    W.Lreal (mask b) = -2 * jumpCoeff T + 2 * (∫ x in Ioi T, b x ∂betaMeasure univ) := by
  obtain ⟨it, id, eq⟩ := arch_tail hb
  have := hw.spectrum.sparse.finite_primeMeasure
  rw [l_cut hw hb, residual_zero hw.spectrum, betaMeasure,
    integral_add_measure id ((int_p hb S).sub (integrable_const _)), eq,
    integral_sub (int_p hb S) (integrable_const _), integral_const, smul_eq_mul, mul_one]
  rw [jumpCoeff, betaMeasure, Measure.restrict_add,
    integral_add_measure it (int_p hb _).integrableOn]
  have e := p_tail hb
  conv_lhs at e =>
    rw [← primeMeasure_add_compl S, integral_add_measure (int_p hb _) (int_p hb _)]
  linarith

lemma cut_tail (hw : IsLieWave S h W) (hb : Cut b T) :
    IntegrableOn (mask b) (window G T)ᶜ W.Ω ∧
    W.Lreal (mask b) = -2 * jumpCoeff T + ∫ z in (window G T)ᶜ, mask b z ∂W.Ω := by
  let x (z : TimeGroup G) := z.1.toAdd
  let P := x ⁻¹' Ioi T
  let N := (·⁻¹) ⁻¹' P
  have xm : Measurable x := by unfold x; fun_prop
  have pm : MeasurableSet P := xm measurableSet_Ioi
  let ν := (betaMeasure univ).restrict (Ioi T)
  have hi : Integrable b ν := by
    exact (arch_tail hb).1.add_measure (int_p hb _).integrableOn
  have hp : MeasurePreserving x (W.Ω.restrict P) ν := by
    unfold ν
    rw [← hw.marginal, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi hb.pos.le)]
    exact (show MeasurePreserving x W.Ω _ from ⟨xm, rfl⟩).restrict_preimage measurableSet_Ioi
  have hn : MeasurePreserving (x ∘ (·⁻¹)) (W.Ω.restrict N) ν :=
    hp.comp ((show MeasurePreserving (·⁻¹) W.Ω W.Ω from
      ⟨measurable_inv, hw.map_inv_eq⟩).restrict_preimage pm)
  have pos := hb.pos
  have disj : Disjoint N P := disjoint_left.mpr (by
    simp only [P, N, x, mem_preimage, mem_Ioi, Prod.fst_inv, toAdd_inv]
    intro z h1 h2; linarith)

  have e : (window G T)ᶜ = N ∪ P := by
    ext z
    simp [window, N, P, x, lt_abs]
    exact or_comm
  rw [e]
  have one {S} {f} (hm : MeasurePreserving f (W.Ω.restrict S) ν)
      (heq : mask b = b ∘ f) :
      IntegrableOn (mask b) S W.Ω ∧ (∫ z in S, mask b z ∂W.Ω) = ∫ t, b t ∂ν := by
    rw [heq]
    refine ⟨hm.integrable_comp_of_integrable hi, ?_⟩
    rw [← hm.map_eq, integral_map hm.measurable.aemeasurable]
    · rfl
    · exact hb.smooth.continuous.aestronglyMeasurable
  obtain ⟨ip, ep⟩ := one hp rfl
  obtain ⟨ine, en⟩ := one hn (by ext; simp [mask, x, hb.even])
  refine ⟨ine.union ip, ?_⟩
  rw [scalar_tail hw hb, setIntegral_union disj pm ine ip, ep, en, ← two_mul]

end

/-!
# Weighted jump formula
Smooth signals; and switching to a closed window.
-/

@[expose] public section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsCompactLie G]
  [MeasurableSpace G] [BorelSpace G]

open TimeGroup
variable {S : Set Nat.Primes} {h : Nat.Primes → Measure G} {W : LieWave G}
  {F : TimeGroup G → ℝ} {b : ℝ → ℝ} {T : ℝ}

/- Apply decomposition to autocorrelation with its value at 1 times cutoff
subtracted. Difference is multiple of cutoff times jump by span. -/
lemma weighted_smooth (hw : IsLieWave S h W) (hf : IsGroupTest F)
    (hb : Cut b T) (hs : SpanLE F T) :
    Integrable (fun z => mask b z * jump F z) W.Ω ∧
    (modeEnergy S h F).toReal =
      poleCost F - W.Lreal (mask b) / 2 * corr F F 1 +
        (∫ z, mask b z * jump F z ∂W.Ω) / 4 - W.diff (corr F F) / 2 := by
  let y := -corr F F 1
  let d := corr F F + y • mask b
  have hd : IsGroupTest d := (hf.corr hf).add (hb.test.const_smul y)
  obtain ⟨hi, eq⟩ := hw.decomp_real hd
    (by intro z; simp [d, corr_inv, mask, hb.even]) (by simp [d, y, mask, hb.zero])
  have e : (fun z => mask b z * jump F z) = (fun z => -2 * d z) := by
    ext z
    rw [jump_eq hf.isSignal]
    by_cases hz : corr F F z = 0
    · simp [d, y, hz]; ring

    · have hone : mask b z = 1 := hb.one (hs.corr_support hz)
      simp [d, y, hone]; ring
  rw [e, integral_const_mul, (parseval hw hf).2]
  refine ⟨hi.const_mul _, ?_⟩
  have ez : W.diff (y • mask b) = 0 := by
    rw [W.diff_eq_iteratedDeriv (hb.test.const_smul y).smooth]
    simp [mask, iteratedDeriv_const]
  dsimp only [d] at eq
  rw [hw.Lreal_add (hf.corr hf) (hb.test.const_smul y), hw.Lreal_smul _ hb.test,
    W.diff_add (hf.corr hf).smooth (hb.test.const_smul y).smooth, ez] at eq
  dsimp only [d, y] at *
  linarith

lemma weighted_integrable_iff (hw : IsLieWave S h W) (hf : IsSignal F) (hb : Cut b T) :
    Integrable (fun z => mask b z * jump F z) W.Ω ↔ IntegrableOn (jump F) (window G T) W.Ω := by
  have ht := (cut_tail hw hb).1
  have it : IntegrableOn (fun z => mask b z * jump F z) (window G T)ᶜ W.Ω :=
    ht.integrable.mul_bdd (continuous_jump hf).aestronglyMeasurable (ae_of_all _ fun z => by
      simpa [abs_of_nonneg (jump_nonneg F z)] using jump_le hf z)

  have e : EqOn (fun z => mask b z * jump F z) (jump F) (window G T) :=
    fun z hz => by simp [show mask b z = 1 from hb.one hz]
  rw [← integrableOn_congr_fun e (compact_window ..).measurableSet]
  exact ⟨fun h => h.integrableOn, fun h => by simpa using h.union it⟩

/- Switch weighted jump formula to sharp window. Correction outside window
using jump there = twice correlation at 1; matches `cut_tail`. -/
lemma weighted_eq (hw : IsLieWave S h W) (hf : IsSignal F)
    (hb : Cut b T) (hs : SpanLE F T)
    (hi : Integrable (fun z => mask b z * jump F z) W.Ω) :
    poleCost F - W.Lreal (mask b) / 2 * corr F F 1 +
        (∫ z, mask b z * jump F z ∂W.Ω) / 4 =
      poleCost F + jumpCoeff T * (∫ x, F x ^ 2 ∂kappa G) +
        (∫ z in window G T, jump F z ∂W.Ω) / 4 := by
  have e : EqOn (fun z => mask b z * jump F z) (jump F) (window G T) :=
    fun z hz => by simp [show mask b z = 1 from hb.one hz]
  have e' : EqOn (fun z => mask b z * jump F z)
      (fun z => mask b z * (2 * corr F F 1)) (window G T)ᶜ := by
    intro z hz
    have : corr F F z = 0 := not_not.mp (fun hn => hz (hs.corr_support hn))
    simp [jump_eq hf, this]
  have hm := (compact_window G T).measurableSet
  rw [(cut_tail hw hb).2, ← corr_one, ← integral_add_compl hm hi,
    setIntegral_congr_fun hm e, setIntegral_congr_fun hm.compl e', integral_mul_const]
  ring

open scoped Pointwise

lemma disjoint (hw : IsLieWave S h W) {H : TimeGroup G → ℝ}
    (hf : IsGroupTest F) (hh : IsGroupTest H) (hd : Disjoint (tsupport F) (tsupport H)) :
    DisjointCost (modeEnergy S h) W.Ω F H := by
  have t := hf.corr hh
  have s : tsupport (corr F H) ⊆ (tsupport F)⁻¹ * tsupport H :=
    closure_minimal (corr_support.trans (mul_subset_mul (inv_subset_inv.mpr (subset_tsupport _))
      (subset_tsupport _))) (hf.hasCompactSupport.inv.mul hh.hasCompactSupport).isClosed
  have off : 1 ∉ tsupport (corr F H) := by
    intro hn
    obtain ⟨x, hx, y, hy, hxy⟩ := s hn
    exact disjoint_left.mp hd hx ((inv_eq_of_mul_eq_one_right hxy) ▸ hy)
  refine ⟨(parseval hw (hf.add hh)).1, hw.finiteOffOne.integrable t.continuous
    t.hasCompactSupport off, ?_⟩
  have eq := hw.Lreal_inv t
  simp only [corr_inv] at eq
  rw [(parseval hw (hf.add hh)).2, (parseval hw hf).2, (parseval hw hh).2,
    corr_add hf.isSignal hh.isSignal, hw.Lreal_add ((hf.corr hf).add t)
      ((hh.corr hf).add (hh.corr hh)), hw.Lreal_add (hf.corr hf) t,
    hw.Lreal_add (hh.corr hf) (hh.corr hh), eq, hw.off_real t off]
  ring

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Wave
