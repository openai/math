module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.MatchesFrob
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModeSpectral
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModePrimes
public import OAI.NumberTheory.Langlands.ExplicitArtinDefs
public import OAI.NumberTheory.Langlands.Explicit.Uniqueness.UniquenessAPI
public import OAI.NumberTheory.Langlands.FiniteArtinTheory.FiniteArtinAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ArtinComparison.ArtinAPI
import OAI.NumberTheory.Langlands.WeilTest
import OAI.NumberTheory.Langlands.FrequencyBound.FrequencyBasic
import OAI.NumberTheory.Langlands.EulerAnalytic
import OAI.NumberTheory.Langlands.Approximation
import OAI.NumberTheory.Langlands.ArtinBasic
import OAI.NumberTheory.Langlands.PrimeSummable
import OAI.NumberTheory.Langlands.ArithmeticIntersections.CharMoment
import OAI.NumberTheory.Langlands.URep.URepBasic
import OAI.NumberTheory.Langlands.RamPrimes

/-!
# Comparing a mode with Artin explicit data
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ContDiff

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {S : Set Nat.Primes} {h : Nat.Primes → Measure Gal(K/ℚ)}
  {w : Kernel ℝ Gal(K/ℚ)} (hs : IsSpectrum S h) (hw : HasFullLaw S h w)
  {ρ : UDual Gal(K/ℚ)} {D : ExplicitData} (hd : IsArtinExplicit ρ.char D)
include hs hw hd


lemma fullCoeff_eq_of_frob {p : Nat.Primes} (hp : p ∉ S)
    (hu : ∀ v : FinPlace K, v.p = p → v.ramIdx ℚ = 1)
    (hf : ∀ᵐ g ∂h p, ∃ v : FinPlace K, v.p = p ∧ g = v.arFrob ℚ)
    (j : ℕ+) :
    fullCoeff w ρ (p,j) = D.coeff (p,j) := by
  have := hs.prob p
  have hz : (ρ.dim : ℂ) ≠ 0 := by exact_mod_cast ρ.dim_pos.ne'
  rw [hw.fullCoeff_of_notMem _ hp, traceCoeff_eq, mul_div_cancel₀ _ hz]
  change (∫ g, ρ.char (g ^ (j : ℕ)) ∂h p) = _
  refine (integral_congr_ae (g := fun _ ↦ D.coeff (p,j)) ?_).trans (by simp)
  filter_upwards [hf] with g hg
  obtain ⟨v,hv,rfl⟩ := hg
  rw [hd.coeff_unramified hv (hu v hv)]

lemma compare_artin [Explicit.Uniqueness]
    (hf : MatchesFrob K S h) (ha : D.IsAnalytic) :
    (∀ f, ContDiff ℝ ∞ f → HasCompactSupport f → modeWave S h ρ f = D.trace f) ∧
    fullCoeff w ρ = D.coeff := by
  have := hw.prob
  have bd : ∀ m, ‖D.coeff m‖ ≤ ρ.dim := hd.norm_coeff_le ρ.urep.norm_char_le
  refine Explicit.Uniqueness.compare (hs.modeWave_isSpectral ρ)
    (hs.modeWave_hasPrimeCoeffs hw ρ) ⟨_, norm_fullCoeff_le _ _⟩ ha ?_ ⟨_, bd⟩ ?_
  · rw [hd.neg, add_zero]
    intro μ hμ
    rcases hd.mem_pos hμ with rfl | rfl <;> norm_num
  obtain ⟨T,hT,hf⟩ := hf
  let b := fun p ↦ primeWeight (p,1)
  have hs1 : Summable (S.indicator b) :=
    summable_subtype_iff_indicator.mp hs.sparse.summable_primeWeight_first
  have hs2 : Summable (T.indicator b) :=
    summable_subtype_iff_indicator.mp hT
  refine ((hs1.add hs2).mul_right (ρ.dim + ρ.dim : ℝ)).of_norm_bounded_eventually ?_
  have hu : ∀ᶠ p in cofinite, ∀ v : FinPlace K, v.p = p → v.ramIdx ℚ = 1 := by
    simp only [← notMem_ramPrimes]
    simpa [eventually_cofinite] using finite_ramPrimes K
  filter_upwards [hu] with p hp
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (primeWeight_pos _).le]
  have hb : 0 ≤ b p := (primeWeight_pos _).le
  by_cases hm : p ∈ S ∨ p ∈ T
  · refine mul_le_mul ?_ ((norm_sub_le _ _).trans (add_le_add (norm_fullCoeff_le _ _ _) (bd _)))
      (norm_nonneg _) ?_
    · change b p ≤ S.indicator b p + T.indicator b p
      simp only [indicator]
      split_ifs <;> simp [hb]
      grind
    · exact add_nonneg (indicator_nonneg (fun _ _ ↦ (primeWeight_pos _).le) _)
        (indicator_nonneg (fun _ _ ↦ (primeWeight_pos _).le) _)
  obtain ⟨hns,hnt⟩ := not_or.mp hm
  rw [fullCoeff_eq_of_frob hs hw hd hns hp (hf _ hns hnt)]
  simp [hns,hnt]

end OAI.NumberTheory.Langlands.ArithmeticIntersections

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Langlands

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

lemma spec_analytic [FiniteArtinTheory] [ArtinTheory] (ρ : UDual Gal(K/ℚ)) :
    IsArtinExplicit ρ.char (artinExplicit ρ.char) ∧ (artinExplicit ρ.char).IsAnalytic := by
  let i : K →ₐ[ℚ] AlgClosure ℚ := IsAlgClosed.lift
  let P := ρ.toParam.comp (AbsGal.res i)
  have hs := FiniteArtinTheory.explicit ρ.toParam i
  rw [ρ.char_toParam] at hs
  rw [hs.artinExplicit_eq]
  have h := artinLaws P 1
  have hu : (1 : HeckeChar ℚ).IsUnitary := fun _ ↦ by simp
  obtain ⟨_,he⟩ := h.hasFE hu
  exact ⟨hs, (h.continuation hu).explicit_isAnalytic he⟩

theorem ArtinComparison.of_theories [FiniteArtinTheory] [ArtinTheory]
    [Explicit.Uniqueness] : ArtinComparison where
  spec ρ := (spec_analytic ρ).1
  smooth hs hm ρ _ hf hc := by
    obtain ⟨_,hw⟩ := hs.fullLaw
    obtain ⟨hd,ha⟩ := spec_analytic ρ
    exact (compare_artin hs hw hd hm ha).1 _ hf hc
  wave hs hm ρ _ hf := by
    obtain ⟨_,hw⟩ := hs.fullLaw
    obtain ⟨hd,ha⟩ := spec_analytic ρ
    have hz := hs.modeZ_bound ρ
    have hi := hf.integrable_angFT hz.growth
    rw [hs.modeWave_expansion ρ hf.continuous hf.hasCompactSupport hi]
    symm
    refine ha.trace_eq (fun g hg hc ↦ ?_) hf ?_
    · rw [← (compare_artin hs hw hd hm ha).1 g hg hc]
      exact hs.modeWave_expansion ρ hg.continuous hc (hz.integrable_angFT hg hc)
    · simpa [Complex.real_smul] using (hz.hasSum_integral hi).summable.neg

end OAI.NumberTheory.Langlands.ArithmeticIntersections
