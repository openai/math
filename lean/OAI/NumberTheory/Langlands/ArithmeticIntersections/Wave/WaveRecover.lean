module

public import OAI.NumberTheory.Langlands.WaveHeight
import all OAI.NumberTheory.Langlands.WaveHeight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveForm
import OAI.NumberTheory.Langlands.JumpBasic
import OAI.NumberTheory.Langlands.Profile.Weight
import OAI.NumberTheory.Langlands.Distribution
import OAI.LieTheory.Langlands.Bump
import OAI.LieTheory.Langlands.Jet
import OAI.LieTheory.Langlands.Approx
import OAI.Analysis.Langlands.SignalDensity
import OAI.Analysis.Langlands.ConvBasic
import OAI.Analysis.Langlands.Corr
import OAI.NumberTheory.Langlands.LieAlg.LieProd

/-!
# Recovery from heights

Autocorrelation polarization followed by approximation: this recovers all nonnegative
test evaluations; they span.
-/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Wave

open Analysis.Langlands LieTheory.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G] [IsCompactLie G]
  [MeasurableSpace G] [BorelSpace G]

open TimeGroup
open scoped Pointwise

variable {H : ℝ → Profile G → ENNReal} {W W' : LieWave G} {F : TimeGroup G → ℝ}

lemma hasWaveHeight_iff : HasWaveHeight H W ↔
    ∀ (f : Profile G) (w), Smooth f → f.mass < w →
      H w f ≠ ⊤ ∧ (H w f).toReal = w * f.moment - W.Lreal (corr f.signal f.signal) / 2 :=
  Iff.rfl

/-- Complex autocorrelation values from the heights, as in wave:cost. -/
lemma recover_corr (hw : IsWaveForm W) (p : HasWaveHeight H W)
    {f : Profile G} {w : ℝ} (hf : Smooth f) (hm : f.mass < w) :
    W.L (fun z => corr f.signal f.signal z) = ↑(2 * (w * f.moment - (H w f).toReal)) := by
  have t := Profile.isGroupTest_signal hf
  rw [← hw.ofReal_Lreal (t.corr t), (p _ _ hf hm).2]
  congr 1
  ring

section

variable {B : TimeGroup G → ℝ}
  {L : (TimeGroup G → ℂ) → ℂ} (h : IsGroupDistribution L)
  (s : ∀ ⦃f⦄, IsGroupTest f → L (fun z => f z⁻¹) = L f)

private def ev (L : (TimeGroup G → ℂ) → ℂ) (F : TimeGroup G → ℝ) : ℂ :=
  L (fun z => F z)

include h

omit [IsCompactLie G] [MeasurableSpace G] [BorelSpace G] in
private lemma ev_add (hb : IsGroupTest B) (hf : IsGroupTest F) :
    ev L (B + F) = ev L B + ev L F := by
  simp only [ev, Pi.add_apply, Complex.ofReal_add]
  exact h.add hb.ofReal hf.ofReal

include s

private lemma polar (hb : IsGroupTest B) (hf : IsGroupTest F) :
    ev L (corr B F) =
      (ev L (corr (B + F) (B + F)) - ev L (corr B B) - ev L (corr F F)) / 2 := by
  have i : ev L (corr F B) = ev L (corr B F) := by
    simpa only [ev, corr_inv] using s (hb.corr hf).ofReal
  rw [corr_add hb.isSignal hf.isSignal,
    ev_add h ((hb.corr hb).add (hb.corr hf)) ((hf.corr hb).add (hf.corr hf)),
    ev_add h (hb.corr hb) (hb.corr hf), ev_add h (hf.corr hb) (hf.corr hf), i]
  ring

variable {L' : (TimeGroup G → ℂ) → ℂ} (h' : IsGroupDistribution L')
  (s' : ∀ ⦃f⦄, IsGroupTest f → L' (fun z => f z⁻¹) = L' f)
  (p : ∀ f : Profile G, Smooth f →
    L (fun z => corr f.signal f.signal z) = L' (fun z => corr f.signal f.signal z))

include h' s' p

private lemma cross (hb : IsGroupTest B) (hf : IsGroupTest F)
    (hb0 : 0 ≤ B) (hf0 : 0 ≤ F) :
    ev L (corr B F) = ev L' (corr B F) := by
  have auto {F : TimeGroup G → ℝ} (hf : IsGroupTest F) (hp : 0 ≤ F) :
      ev L (corr F F) = ev L' (corr F F) := by
    let f : Profile G := ⟨F, hf.isSignal, hp⟩
    have e := p f.profile (Profile.smooth_weight (f := f) hf.smooth _)
    rw [Profile.signal_profile] at e
    exact e
  rw [polar h s hb hf, polar h' s' hb hf, auto hb hb0, auto hf hf0,
    auto (hb.add hf) (add_nonneg hb0 hf0)]

private lemma recover_pos (hf : IsGroupTest F) (hf0 : 0 ≤ F) : ev L F = ev L' F := by
  obtain ⟨K, hK, h1⟩ := exists_compact_mem_nhds (1 : TimeGroup G)
  let I := {U // U ∈ 𝓝 (1 : TimeGroup G)}
  have : Nonempty I := ⟨univ, univ_mem⟩
  have : IsCodirectedOrder I := ⟨fun x y => ⟨⟨_, inter_mem x.2 y.2⟩,
    inter_subset_left, inter_subset_right⟩⟩
  choose b bs bc bt bp bi using fun i : I =>
    exists_smooth_nonneg_integral_one (kappa G) (inter_mem i.2 h1)
  have hb i : IsGroupTest (b i) := ⟨bs i, bc i⟩
  let m i := densityMeasure (kappa G) (b i)
  have pp i : IsProbabilityMeasure (m i) :=
    ⟨by rw [densityMeasure_univ (hb i).isSignal.integrable (bp i), bi]; simp⟩
  have ae i : ∀ᵐ z ∂m i, z ∈ i.val ∩ K :=
    (ae_densityMeasure_mem_support _ (hb i).continuous.measurable).mono fun _ h =>
      bt i (subset_tsupport _ h)
  let f z := (F z : ℂ)
  let g i := measConv (m i) f
  let B i z := b i z⁻¹
  have tB i : IsGroupTest (B i) := (hb i).comp_inv
  have ge i : g i = fun z => (corr (B i) F z : ℂ) := by
    ext z
    rw [corr_eq_mulCorr, mulCorr_eq_mulConv]
    simp [B]
    rw [← measConv_densityMeasure (hb i).continuous.measurable (bp i)]
    simp only [g, m, f, measConv_apply, integral_complex_ofReal]
  have ht {L : (TimeGroup G → ℂ) → ℂ} (h : IsGroupDistribution L) :
      Tendsto (fun i => ev L (corr (B i) F)) atBot (𝓝 (ev L F)) := by
    unfold ev
    simp_rw [← ge]
    refine h.tendsto
      (hK.mul hf.ofReal.hasCompactSupport) (Eventually.of_forall fun i => ⟨?_, ?_⟩) hf.ofReal ?_
    · rw [ge]
      exact ((tB i).corr hf).ofReal
    · exact (support_measConv ((ae i).mono fun _ h => h.2) f).trans
        (mul_subset_mul_left (subset_tsupport f))
    · intro n
      refine tendsto_order.2 ⟨fun _ h => Eventually.of_forall fun _ =>
        h.trans_le (smoothNorm_nonneg ..), fun ε hε => ?_⟩
      obtain ⟨U, hU, h⟩ := exists_smoothNorm_measConv_sub_le (hf.ofReal.smooth.isC n)
        hf.ofReal.hasCompactSupport (half_pos hε)
      filter_upwards [eventually_le_atBot (⟨U, hU⟩ : I)] with i hi
      exact (h _ (pp i) ((ae i).mono fun _ hx => hi hx.1)).trans_lt (half_lt_self hε)
  exact tendsto_nhds_unique ((ht h).congr fun i =>
    cross h s h' s' p (tB i) hf (fun _ => bp i _) hf0) (ht h')

private lemma recover_re (hf : IsGroupTest F) :
    L (fun z => F z) = L' (fun z => F z) := by
  obtain ⟨C, hC⟩ := hf.isSignal.bdd
  have h0 := (norm_nonneg _).trans (hC 1)
  obtain ⟨b, bs, bc, _, bp, be⟩ := exists_smooth_tsupport hf.hasCompactSupport univ_mem
  have hb := (show IsGroupTest b from ⟨bs, bc⟩).const_smul C
  have bu : 0 ≤ C • b := fun z => mul_nonneg h0 (bp z).1
  have fu : 0 ≤ F + C • b := by
    intro z
    by_cases hz : F z = 0
    · simpa [hz] using bu z
    have bo : b z = 1 := subset_of_mem_nhdsSet be (subset_tsupport _ hz)
    simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, bo, smul_eq_mul, mul_one]
    linarith [abs_le.mp (hC z)]
  have e := recover_pos h s h' s' p (hf.add hb) fu
  rw [ev_add h hf hb, ev_add h' hf hb, recover_pos h s h' s' p hb bu] at e
  exact add_right_cancel e

/-- Even among all inversion-invariant distributions, the complex autocorrelation values
in wave:cost (`recover_corr`) determine the distribution uniquely. -/
theorem recover_auto : EqOnTest L L' := by
  intro f hf
  have e : f = (fun z => ((f z).re : ℂ)) + Complex.I • (fun z => ((f z).im : ℂ)) := by
    ext z : 1
    simp [mul_comm Complex.I]
  have hi := hf.im.ofReal.const_smul Complex.I
  rw [e, h.add hf.re.ofReal hi, h'.add hf.re.ofReal hi,
    h.smul _ hf.im.ofReal, h'.smul _ hf.im.ofReal,
    recover_re h s h' s' p hf.re, recover_re h s h' s' p hf.im]

end

theorem recover (hw : IsWaveForm W) (hw' : IsWaveForm W')
    (p : HasWaveHeight H W) (q : HasWaveHeight H W') :
    EqOnTest W.L W'.L := by
  apply recover_auto hw.toIsGroupDistribution (fun _ => hw.inv)
    hw'.toIsGroupDistribution (fun _ => hw'.inv)
  intro f hf
  obtain ⟨w, hm⟩ := exists_gt f.mass
  rw [recover_corr hw p hf hm, recover_corr hw' q hf hm]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Wave
