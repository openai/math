module

public import OAI.NumberTheory.Langlands.EulerData.AnalyticAPI
public import OAI.NumberTheory.Langlands.WeilFormula.WeilAPI
public import OAI.NumberTheory.Langlands.FrequencyBound.Frequency
public import OAI.NumberTheory.Langlands.TimeCorrWeil

/-!
# The atoms for a compact coefficient

A useful summary of P3 spectral information at one coefficient,
including pulse cost in real-valued normalization.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff ComplexConjugate ENNReal

namespace OAI.NumberTheory.Langlands.EulerData

open Analysis.Langlands

variable {F : Type} [Field F] [NumberField F]

/-- Spectrum of the completion, with the only pole term at the actual poles. -/
structure AtomSpectrum (D : EulerData F) (Z : Measure ℝ) (b : ℕ) : Prop where
  tempered : D.Tempered
  law : ∃ m : ℝ → ℕ, (∀ t, Z {t} = m t) ∧
    D.AnalyticLaw (signedSpectrum m (Pi.single 0 b))


variable {D : EulerData F} {Z : Measure ℝ} {b : ℕ}

/-- Build from a frequency trace law. -/
theorem atomSpectrum_of_trace
    (law : SpectralAnalyticTheorem)
    (ht : D.Tempered) (hz : FrequencyBound Z)
    (hi : ∀ t : ℝ, ∃ n : ℕ, Z {t} = n)
    (htrace : ∀ g : ℝ → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g →
      D.trace g = b * (laplace g (-1/2) + laplace g (1/2)) -
        ∑' t, Z.real {t} * angFT g t) :
    D.AtomSpectrum Z b := by
  choose m hm using hi
  refine ⟨ht, m, hm, law ht ⟨?_, ?_, ?_⟩⟩
  · refine (Set.finite_singleton 0).subset ?_
    intro t ht'
    by_contra ht
    exact ht' (Pi.single_eq_of_ne ht _)
  · obtain ⟨C,hC,h⟩ := hz.growth
    refine ⟨C, fun T s hs => ?_⟩
    apply (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hC (Real.log_nonneg (by linarith [abs_nonneg T])))).mp
    refine le_trans ?_ (h T)
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => Nat.cast_nonneg _]
    simp only [ENNReal.ofReal_natCast, ← hm]
    rw [← measure_biUnion_finset (by simp [Set.PairwiseDisjoint, Set.Pairwise]) (by measurability)]
    apply measure_mono
    refine Set.iUnion₂_subset fun t ht => Set.singleton_subset_iff.mpr ?_
    constructor <;> linarith [(abs_le.mp (hs t ht)).1, (abs_le.mp (hs t ht)).2]

  · intro g hg hc
    rw [tsum_eq_single 0, htrace g hg hc]
    · simp [measureReal_def, hm]
    · intro t ht'
      simp [Pi.single_eq_of_ne ht']

theorem AtomSpectrum.center (h : D.AtomSpectrum Z b) :
    (D.completed.ord (1/2) : ℝ) = Z.real {0} := by
  obtain ⟨_,hm,hl⟩ := h.law
  simp [hl.ord, signedSpectrum, measureReal_def, hm]

theorem AtomSpectrum.trace [WeilFormula] (h : D.AtomSpectrum Z 0)
    {g : ℝ → ℂ} (hg : IsWeilTest g) :
    HasSum (fun t => Z.real {t} * angFT g t) (-D.trace g) := by
  obtain ⟨m,hm,hl⟩ := h.law
  have hz := WeilFormula.formula hl.continuation hl.fe.choose_spec hl.order hg
  rw [hl.ord] at hz
  have hi : Function.Injective (Complex.mk (1/2)) :=
    fun _ _ e => congrArg Complex.im e
  replace hz := (hi.hasSum_iff ?_).mpr hz
  · apply hz.congr_fun
    intro t
    have : Complex.mk (1/2) t - 1/2 = Complex.I * t := by apply Complex.ext <;> simp
    simp [-one_div, signedSpectrum, measureReal_def, hm, angFT, this]
  · rintro ⟨x,y⟩ hxy
    have : x ≠ 1/2 := fun e => hxy ⟨y, by rw [e]⟩
    simp [-one_div, signedSpectrum, this]


theorem AtomSpectrum.half [WeilFormula] (h : D.AtomSpectrum Z 0)
    {f : ℝ → ℂ} (hf : IsCorrInput f) :
    HasSum (fun t => Z.real {t} * ‖angFT f t‖ ^ 2)
      (-2 * (D.half (timeCorr f f)).re) := by
  have hs := Complex.hasSum_re (h.trace (isWeilTest_timeCorr hf hf))
  have htrace : (-(D.trace (timeCorr f f))).re = -2 * (D.half (timeCorr f f)).re := by
    simp [EulerData.trace, timeCorr_neg]
    ring
  rw [htrace] at hs
  refine hs.congr_fun fun t => ?_
  rw [angFT_timeCorr hf.integrable hf.integrable, Complex.conj_mul',
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

end OAI.NumberTheory.Langlands.EulerData

