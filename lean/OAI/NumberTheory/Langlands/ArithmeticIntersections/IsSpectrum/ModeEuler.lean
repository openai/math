module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModeSpectral
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModePrimes
public import OAI.NumberTheory.Langlands.EulerData.EulerCompare
public import OAI.NumberTheory.Langlands.EulerData.ResidueTheory.ResidueAPI
import OAI.NumberTheory.Langlands.FrequencyBound.FrequencyBasic
import OAI.NumberTheory.Langlands.PrimeSummable
import OAI.NumberTheory.Langlands.UDual.Schur

/-!
# Readout for tempered Euler data matching a mode
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Set Complex
open scoped ContDiff

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.IsSpectrum

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  {S : Set Nat.Primes} {h : Nat.Primes → Measure G} (hs : IsSpectrum S h)
  {ρ : UDual G}
  {K : Type} [Field K] [NumberField K] {D : EulerData K}
  (hc : D.HasContinuation) {ε : ℂˣ} (he : D.HasFE ε)
include hs hc he

lemma mode_mass_order [EulerData.ResidueTheory]
    (trace : ∀ f, ContDiff ℝ ∞ f → HasCompactSupport f → modeWave S h ρ f = D.trace f)
    (t : ℝ) :
    (D.completed.ord (1/2 + I*t) : ℝ) = (modeZ S h ρ).real {t} := by
  classical
  have hz := hs.modeZ_bound ρ
  have e := EulerData.ResidueTheory.readout hc he (modePolar ρ)
    (fun u ↦ -((modeZ S h ρ).real {u} : ℂ))
    ⟨2,by simpa [abs_of_nonneg measureReal_nonneg] using hz.summable_weight⟩
    (fun f hf hg ↦ by
      rw [← trace f hf hg, hs.modeWave_expansion ρ hf.continuous hg (hz.integrable_angFT hf hg)])
    (I*t)
  have h1 : (1:ℂ)/2 ≠ I*t := by intro hh; have := congrArg re hh; norm_num at this
  have h2 : -(1:ℂ)/2 ≠ I*t := by intro hh; have := congrArg re hh; norm_num at this
  simp [modePolar, -one_div, h1, h2] at e
  exact_mod_cast e

variable [IsTopologicalGroup G] [BorelSpace G] [Explicit.Uniqueness] (hd : D.Tempered)
  {T : Set Nat.Primes} (hT : Summable (fun p : T ↦ primeWeight (p,1)))
  (first : ∀ᶠ p in cofinite, p ∉ S → p ∉ T →
    (∫ g, ρ.char g ∂h p) = D.explicit.coeff (p,1))
include hd hT first

lemma mode_euler :
    ∀ f, ContDiff ℝ ∞ f → HasCompactSupport f → modeWave S h ρ f = D.trace f := by
  obtain ⟨w,hw⟩ := hs.fullLaw
  have := hw.prob
  refine (EulerData.compare hc he hd (hs.modeWave_isSpectral ρ)
    (hs.modeWave_hasPrimeCoeffs hw ρ) ⟨_,norm_fullCoeff_le w ρ⟩ ?_).1
  obtain ⟨C,hC⟩ := hd.growth.explicit_bdd
  let b := fun p ↦ primeWeight (p,1)
  have hs1 : Summable (S.indicator b) :=
    summable_subtype_iff_indicator.mp hs.sparse.summable_primeWeight_first
  have hs2 : Summable (T.indicator b) := summable_subtype_iff_indicator.mp hT
  refine ((hs1.add hs2).mul_right (ρ.dim + C)).of_norm_bounded_eventually ?_
  filter_upwards [first] with p hp
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (primeWeight_pos _).le]
  by_cases hm : p ∈ S ∨ p ∈ T
  · have hle : b p ≤ S.indicator b p + T.indicator b p := by
      have hb : 0 ≤ b p := (primeWeight_pos _).le
      simp only [indicator]; split_ifs <;> grind
    exact mul_le_mul hle ((norm_sub_le _ _).trans (add_le_add (norm_fullCoeff_le _ _ _) (hC _)))
      (norm_nonneg _) ((primeWeight_pos _).le.trans hle)
  obtain ⟨hns,hnt⟩ := not_or.mp hm
  have hz : (ρ.dim : ℂ) ≠ 0 := by exact_mod_cast ρ.dim_pos.ne'
  rw [hw.fullCoeff_of_notMem _ hns, traceCoeff_eq_charMoment, charMoment, mul_div_cancel₀ _ hz]
  simp [hp hns hnt, hns,hnt]

lemma mode_order_pos [EulerData.ResidueTheory] {t : ℝ}
    (ht : t ∈ (modeMeasure S h ρ).support) :
    0 < D.completed.ord (1/2 + I*t) := by
  have e := hs.mode_mass_order hc he (hs.mode_euler hc he hd hT first) t
  have hz := hs.modeZ_bound ρ
  have ha := hs.modeZ_lower ρ ht
  have hp : (0:ℝ) < D.completed.ord (1/2 + I*t) := by
    rw [e]
    have := hz.growth.isLocallyFiniteMeasure
    exact ENNReal.toReal_pos ((zero_lt_one.trans_le ha).ne') (measure_singleton_lt_top.ne)
  exact_mod_cast hp

end OAI.NumberTheory.Langlands.ArithmeticIntersections.IsSpectrum
