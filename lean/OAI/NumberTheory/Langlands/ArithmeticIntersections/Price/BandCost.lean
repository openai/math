module

public import OAI.NumberTheory.Langlands.PriceArchAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.BandEval

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.BandShape
import OAI.MeasureTheory.Langlands.FiniteHaarProbability
import OAI.NumberTheory.Langlands.ArchBasic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Archimedean cost of a band
-/

public noncomputable section

open MeasureTheory Real NumberField Multiplicative Set
open scoped BigOperators ComplexConjugate

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

open Analysis.Langlands MeasureTheory.Langlands

@[simp] lemma archChord_zero_left (H : ℝ → ℂ) : archChord 0 H = 0 := by
  have h : timeCorr 0 H = fun _ => 0 := by ext1; simp [timeCorr]
  simp [archChord, h]

@[simp] lemma archChord_zero_right (F : ℝ → ℂ) : archChord F 0 = 0 := by
  have h : timeCorr F 0 = fun _ => 0 := by ext1; simp [timeCorr]
  simp [archChord, h]

private lemma moment_expect {G : Type} [Group G] [Fintype G] [TopologicalSpace G]
    [DiscreteTopology G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (f : Profile G) :
    f.moment = 𝔼 g, ∫ x : ℝ, exp x * f (ofAdd x, g) := by
  have h : Integrable (fun z => exp z.1.toAdd * f z) (TimeGroup.kappa G) := by
    convert! (f.weight 1).integrable using 1
    funext z
    simp
  rw [Profile.moment, TimeGroup.kappa, integral_prod_symm _ h, integral_fintype Integrable.of_finite,
    Fintype.expect_eq_sum_div_card]
  simp only [haarProb_real_singleton, Nat.card_eq_fintype_card, smul_eq_mul,
    ← Finset.mul_sum, div_eq_inv_mul]
  rfl

variable {F : ℝ → ℂ} {a ℓ t : ℝ}

private lemma exp_delta (b y : ℝ) : exp (b + y) - exp b = 2 * exp (b + y / 2) * sinh (y/2) := by
  rw [sinh_eq]
  have h₁ : exp (b + y/2) * exp (y/2) = exp (b + y) := by
    rw [← exp_add]; ring_nf
  have h₂ : exp (b + y/2) * exp (-(y/2)) = exp b := by
    rw [← exp_add]; ring_nf
  rw [← h₁, ← h₂]
  ring

lemma timeCorr_of_stripe (hl : 0 < ℓ)
    (hF : ∀ x, F x = (Ioc a (a + ℓ)).indicator (fun y => (↑(exp (y/2) * t) : ℂ)) x)
    {x : ℝ} (hx : 0 ≤ x) :
    timeCorr F F x = (↑(t ^ 2 * (exp (a + ℓ) - exp a)) : ℂ) * bandR ℓ x := by
  have h : (fun y => conj (F y) * F (y + x)) =
      (Ioc a (a + (ℓ - x))).indicator (fun y => (↑(t^2 * exp (x/2) * exp y) : ℂ)) := by
    funext y
    rw [hF y, hF (y+x)]
    have he : y ∈ Ioc a (a + (ℓ - x)) ↔ y ∈ Ioc a (a + ℓ) ∧ y+x ∈ Ioc a (a + ℓ) := by
      simp only [mem_Ioc]
      constructor
      · rintro ⟨_,_⟩; constructor <;> constructor <;> linarith
      · rintro ⟨⟨_,_⟩,_,_⟩; constructor <;> linarith
    simp only [indicator, he, ite_and]
    split_ifs <;> try solve | simp
    have hp : exp (y/2) * exp ((y+x)/2) = exp (x/2) * exp y := by
      rw [← exp_add, ← exp_add]; ring_nf
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1
    linear_combination t^2 * hp
  rw [timeCorr, h, integral_indicator measurableSet_Ioc, integral_complex_ofReal, bandR,
    ← Complex.ofReal_mul]
  congr 1
  split_ifs with hs
  · rw [integral_const_mul, ← intervalIntegral.integral_of_le (by linarith), integral_exp,
      exp_delta a (ℓ - x), exp_delta a ℓ]
    have hn := (sinh_pos_iff.mpr (half_pos hl)).ne'
    have hp : exp (x/2) * exp (a + (ℓ-x)/2) = exp (a + ℓ/2) := by
      rw [← exp_add]; ring_nf
    rw [← hp]
    field_simp
  · rw [Ioc_eq_empty_of_le (by linarith), setIntegral_empty, mul_zero]

variable {K : Type} [Field K] [NumberField K]

lemma archDiag_of_stripe (hl : 0 < ℓ)
    (hF : ∀ x, F x = (Ioc a (a + ℓ)).indicator (fun y => (↑(exp (y/2) * t) : ℂ)) x) :
    archDiag K F - beta K * archChord F F = (timeCorr F F 0).re * (2 * bandRate K ℓ) := by
  have h := congrArg Complex.re (archDist_band (q := timeCorr F F) (beta K) hl (by
    intro x hx
    rw [timeCorr_of_stripe hl hF hx, timeCorr_of_stripe hl hF le_rfl,
      bandR_zero hl, Complex.ofReal_one, mul_one]))
  rw [Complex.add_re, Complex.re_ofReal_mul, neg_mul, Complex.neg_re, Complex.re_ofReal_mul] at h
  unfold archDiag archChord bandRate
  linear_combination -h

variable [IsGalois ℚ K] {φ : K →+* ℂ}
local notation "G" => Gal(K/ℚ)
variable {c g : Gal(K/ℚ)} {f : Profile Gal(K/ℚ)}

lemma archChord_of_single (hc : ComplexEmbedding.IsConj φ c)
    (hf : ∀ h, h ≠ g → track f h = 0) (h σ : G) :
    archChord (track f h) (track f (h * (σ * c * σ⁻¹))) =
      beta K * archChord (track f h) (track f h) := by
  rcases beta_of_isConj hc with ⟨rfl, hb⟩ | ⟨hne, hb⟩
  · simp [hb]
  rw [hb, zero_mul]
  by_cases hh : h = g
  · have : h * (σ * c * σ⁻¹) ≠ g := by
      simpa [hh, mul_inv_eq_one] using hne
    rw [hf _ this, archChord_zero_right]
  · rw [hf _ hh, archChord_zero_left]

omit [IsGalois ℚ K] in
private lemma timeCorr_zero_of_binary (hf : ∀ z, f z = 0 ∨ f z = t) (h : G) :
    (timeCorr (track f h) (track f h) 0).re = (∫ x : ℝ, exp x * f (ofAdd x, h)) * t := by
  have hp : (fun y => conj (track f h y) * track f h (y+0)) =
      fun y => (↑(exp y * f (ofAdd y, h) * t) : ℂ) := by
    funext y
    rw [add_zero, track, Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1
    rw [Profile.signal_apply, toAdd_ofAdd]
    rcases hf (ofAdd y, h) with hy | hy
    · simp [hy]
    · have : exp (y/2) * exp (y/2) = exp y := by rw [← exp_add, add_halves]
      rw [hy, ← this]
      ring
  rw [timeCorr, hp, integral_complex_ofReal, Complex.ofReal_re, integral_mul_const]

lemma archCost_colored (hc : ComplexEmbedding.IsConj φ c)
    (g : G) (a : ℝ) (hl : 0 < ℓ) (ht : 0 ≤ t) :
    archCost K c (Profile.colored a (a + ℓ) {g} t) =
      (Profile.colored a (a + ℓ) {g} t).moment * t * bandRate K ℓ := by
  classical
  set f := Profile.colored a (a + ℓ) {g} t
  have hF (h : G) (x : ℝ) : track f h x = (Ioc a (a + ℓ)).indicator
      (fun y => (↑(exp (y/2) * (if h = g then t else 0)) : ℂ)) x := by
    simp [track, f, Profile.colored, Profile.coe_bar, indicator, ite_and, max_eq_left ht]
    split_ifs <;> simp
  have hf (h : G) (hne : h ≠ g) : track f h = 0 := by
    funext x
    rw [hF]
    simp [hne]
  have hb (z) : f z = 0 ∨ f z = t := by
    simp only [f, Profile.colored, Profile.coe_bar, indicator, max_eq_left ht]
    split <;> simp
  unfold archCost
  simp_rw [archChord_of_single hc hf, Fintype.expect_const,
    fun h => archDiag_of_stripe (K := K) hl (hF h), timeCorr_zero_of_binary hb]
  rw [← Finset.expect_mul, ← Finset.expect_mul, ← moment_expect]
  ring

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
