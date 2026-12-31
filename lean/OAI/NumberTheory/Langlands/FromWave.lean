module

public import OAI.NumberTheory.Langlands.HasFreq
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Spectra
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.FieldLaws
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.IntegralSub
public import OAI.NumberTheory.Langlands.FundamentalCurve.CharacterLaw.Character
import OAI.NumberTheory.Langlands.TimeMultLemmas
import OAI.NumberTheory.Langlands.FrequencyBound.FrequencyBasic

/-!
# From the character formula to frequencies
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped ContDiff ENNReal
open FundamentalCurve _root_.MeasureTheory

namespace FundamentalCurve.Wave

variable {G : Type*} [Group G] [TopologicalSpace G]
    (E : URep.Class (TimeGroup G))

/-- Switch between the conventions for `E` and for `X = E.dual`. -/
theorem poleTerm_dual (f : ℝ → ℂ) :
    poleTerm E.dual f = EulerData.poleTerms E.timeMult f := by
  unfold poleTerm EulerData.poleTerms
  rw [← (Equiv.neg ℝ).tsum_eq]
  simp only [Equiv.neg_apply, URep.Class.timeMult_dual, neg_neg,
    Complex.ofReal_neg, mul_neg, ← sub_eq_add_neg]
  exact tsum_congr fun _ ↦ congrArg (_ * ·) (add_comm ..)

theorem TimeSpectral.hasFreq {F : Type} [Field F] [NumberField F] {D : EulerData F}
    {L Z} (hs : TimeSpectral L Z)
    (hD : ∀ f, ContDiff ℝ ∞ f → HasCompactSupport f →
      L (fun z ↦ f z.1.toAdd * E.dual.char z) = D.trace f) :
    D.HasFreq (Z E.dual) E.timeMult where
  bound := hs.bound E.dual
  poles := E.finite_timeMult_support
  trace f hf hc := by rw [← hD f hf hc, hs.formula E.dual hf hc, poleTerm_dual]

end FundamentalCurve.Wave


namespace HeckeLFunctions

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [Stabilizers K] [FullLocal K] [MeasurableSpace K] [Wave K]
    [CharacterLaw K] [Wave.FieldLaws K]
    {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}

theorem hasFreq (E : URep.Class (ZF K ι)) :
    E.euler.HasFreq (Wave.freqSub (KF K ι) E.dual) E.timeMult :=
  (Wave.FieldLaws.time_sub (KF K ι)).hasFreq E (CharacterLaw.formula E)

/-- Preliminary natural multiplicities, even before harmonic realization. -/
theorem spectrum_of_wave [Wave.Integral K] (E : URep.Class (ZF K ι)) :
    ∃ m, E.euler.HasSpectrum m E.timeMult ∧ ∀ t, Wave.freqSub (KF K ι) E.dual {t} = m t := by
  have h := hasFreq E
  have := h.bound.growth.isLocallyFiniteMeasure
  choose m hm using fun t ↦ Wave.freqSub_nat (KF K ι) E.dual t
    (isCompact_singleton.measure_lt_top.ne)
  exact ⟨m,h.hasSpectrum hm,hm⟩

variable (K) in
theorem hasSpectra_of_wave [Wave.Integral K] : HasSpectra K where
  spectrum E := (spectrum_of_wave E).imp fun _ ↦ And.left

end HeckeLFunctions

end OAI.NumberTheory.Langlands
