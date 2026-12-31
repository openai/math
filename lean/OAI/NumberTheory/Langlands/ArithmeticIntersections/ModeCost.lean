module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraTrivial
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PulseStar
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ShortTest
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BetaOsc
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PairSparse
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScalarPair
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelGrowth
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ResidualInversion
import OAI.NumberTheory.Langlands.ArithmeticIntersections.CharMoment
import OAI.NumberTheory.Langlands.UnitDecay
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# Absolute growth and the fixed short-test cost

P1 modes:cost and modes:growth. Use B_* at 0 as in the paper to bound
the residual, then test at arbitrary shifts with a fixed short smooth test.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections
open _root_.MeasureTheory Set
open Real
open scoped Real

/-- Contribution of omitted primes to total weight. -/
def omissionWeight (S : Set Nat.Primes) : ℝ := ∑' p : S, primeWeight (p,1)

lemma omissionWeight_nonneg (S) : 0 ≤ omissionWeight S :=
  tsum_nonneg fun _ => (primeWeight_pos _).le

/-- Scalar baseline; absolute since omitting sparse primes doesn't change spectral mass. -/
def costStar : ℝ := shortCoeff (spectralMeasure ∅ 1 1) 1 pulseStar

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]

section
variable (S : Set Nat.Primes) (h : Nat.Primes → Measure G)

/-- Fixed cost c_ρ. -/
def modeCost (ρ : UDual G) : ℝ :=
  shortCost pulseStar (modeMeasure S h ρ)

/-- Gap δ_ρ above the scalar mode for the short coefficient. -/
def modeDelta (ρ : UDual G) : ℝ :=
  shortCoeff (modeMeasure S h ρ) (poleCoeff ρ) pulseStar - costStar

lemma modeCost_nonneg (ρ : UDual G) : 0 ≤ modeCost S h ρ :=
  shortCost_nonneg ..

lemma modeDelta_eq {ρ : UDual G} (hn : ρ ≠ 1) :
    modeDelta S h ρ = modeCost S h ρ - costStar := by
  classical
  simp [modeDelta, shortCoeff_eq, poleCoeff_ite, hn, modeCost]

end

variable {S : Set Nat.Primes} {h : Nat.Primes → Measure G}

lemma ScalarSpectrum.measure_absolute {μ} (hp : ScalarSpectrum S μ) (hs : IsSparse S) :
    μ = spectralMeasure ∅ 1 1 :=
  ((hp.to_pair hs).change_fast
    (fastWeights_of_cosparse (by simp) (by simp) hs Set.Subset.rfl (empty_subset _) (by simp))).eq_spectralMeasure

namespace IsSpectrum

lemma modeDelta_nonneg (hs : IsSpectrum S h) (ρ) : 0 ≤ modeDelta S h ρ := by
  rw [modeDelta,costStar, ← hs.scalar.measure_absolute hs.sparse]
  exact sub_nonneg.mpr ((hs.resolvent _ pulseStar_shortTest).le ρ)

variable [IsTopologicalGroup G] [BorelSpace G]

lemma modeCost_one (hs : IsSpectrum S h) :
    modeCost S h 1 = costStar + shortPole pulseStar := by
  rw [modeCost,costStar,shortCoeff_eq,hs.modeMeasure_one,
    hs.scalar.measure_absolute hs.sparse]
  ring

lemma modeDelta_one (hs : IsSpectrum S h) : modeDelta S h 1 = 0 := by
  rw [modeDelta,poleCoeff_one,hs.modeMeasure_one,
    hs.scalar.measure_absolute hs.sparse,costStar,sub_self]

end IsSpectrum

private lemma log_low (t : ℝ) : 1 ≤ 2*log (2+|t|) := by
  have h : log 2 ≤ log (2+|t|) := log_le_log (by norm_num) (by simp)
  linarith [one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)]

lemma residual_bound {B} (hb : ShortTest B) (hv : 0 < ∫ t, shortPower B t) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {S a p M r b}, IsSpectralPair S a p M r → |a| ≤ 1 →
      HasBetaVariation S b r → ∀ t, |r t| ≤
        K * (shortCost B M + omissionWeight S + log (2+|t|)) := by
  let P := shortPower B
  let N := ∫ t, P t
  have hn : 0 ≤ N := hv.le
  let L := ∫ t, P t * log (2+|t|)
  have hl : 0 ≤ L := integral_nonneg fun t =>
    mul_nonneg (shortPower_nonneg ..) (by linarith [log_low t])
  obtain ⟨C,hC,bound⟩ := betaVariation_sub_le_uniform
  have hp := hb.pole_nonneg
  refine ⟨(C*(2*L + N) + 2*π*(1 + 2*shortPole B)) / N, by positivity, ?_⟩
  intro S a p M r b pair ha var t
  let H := shortCost B M + omissionWeight S + log (2+|t|)
  have hc := shortCost_nonneg B M
  have h1 : 1 ≤ 2*H := by unfold H; linarith [omissionWeight_nonneg S, log_low t]
  have e : (∫ u, P u * r u) = (shortCost B M - a*shortPole B) * (2*π) := by
    rw [← shortCoeff_eq,hb.formula pair, div_mul_cancel₀ _ (by positivity)]
  have avg : |∫ u, P u * r u| ≤ 2*π*(1 + 2*shortPole B) * H := by
    rw [e, abs_mul, abs_of_pos (show 0 < 2*π by positivity), mul_comm _ (2*π), mul_assoc (2*π)]
    gcongr
    refine (abs_sub (shortCost B M) (a * shortPole B)).trans ?_
    rw [abs_of_nonneg hc, abs_mul, abs_of_nonneg hp, add_mul, one_mul, mul_right_comm]
    exact add_le_add (by unfold H; linarith [omissionWeight_nonneg S, log_low t])
      (mul_le_mul_of_nonneg_right (ha.trans h1) hp)
  have osc (u) : |r t - r u| ≤ C * (log (2+|u|) + H) := by
    refine (bound var t u).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    have le : log (2+|t-u|) ≤ log (2+|t|) + log (2+|u|) := by
      rw [← log_mul (by positivity) (by positivity)]
      exact log_le_log (by positivity)
        (by nlinarith [abs_sub t u,abs_nonneg t,abs_nonneg u])
    unfold H omissionWeight
    linarith
  have err : |N*r t - ∫ u, P u * r u| ≤ C*(2*L + N) * H := by
    unfold N
    rw [← integral_mul_const,
      ← integral_sub (hb.int_power.mul_const _) (hb.int_residual pair)]
    calc
      _ ≤ ∫ u, C * (P u * log (2+|u|) + P u * H) := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le
          ((hb.power_log.add (hb.int_power.mul_const H)).const_mul C)
          (ae_of_all _ (fun u => ?_))
        simp only [← mul_sub, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (shortPower_nonneg ..)]
        exact (mul_le_mul_of_nonneg_left (osc u) (shortPower_nonneg ..)).trans_eq (by ring)
      _ = C * (L + N * H) := by
        rw [integral_const_mul, integral_add hb.power_log (hb.int_power.mul_const H),
          integral_mul_const]
      _ ≤ C * (2*L + N) * H := by
        rw [mul_assoc C _ H,add_mul]
        gcongr
        linarith [mul_le_mul_of_nonneg_right h1 hl]
  rw [div_mul_eq_mul_div,le_div_iff₀' hv,add_mul]
  have n : N * |r t| = |N*r t| := by rw [abs_mul,abs_of_nonneg hn]
  rw [n]
  simpa only [sub_add_cancel] using (abs_add_le _ _).trans (add_le_add err avg)

/-- Uniform pointwise and interval bounds. -/
structure HasCostBounds (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  bounds : ∀ {S a p M r b}, IsSpectralPair S a p M r → |a| ≤ 1 →
    HasBetaVariation S b r → ∀ t,
    |r t| ≤ K * (shortCost pulseStar M + omissionWeight S + log (2+|t|)) ∧
    M (Icc (t-1) (t+1)) ≤ ENNReal.ofReal (K * (shortCost pulseStar M + omissionWeight S + log (2+|t|)))

lemma hasCostBounds_exists : ∃ K, HasCostBounds K := by
  have pos : 0 < ∫ t, shortPower pulseStar t :=
    integral_pos_of_integrable_nonneg_nonzero (shortPower_continuous _)
      pulseStar_shortTest.int_power (shortPower_nonneg _)
      (x := 0) (pow_ne_zero _ (norm_ne_zero_iff.mpr (angFT_pulseStar_ne_zero _)))
  obtain ⟨K,hK,bound⟩ := residual_bound pulseStar_shortTest pos
  obtain ⟨U,hU,unit⟩ := representsKernel_unit 1
  let C := max K (U * (2 + 3*K))
  refine ⟨C, hK.trans (le_max_left ..), ?_⟩
  intro S a p M r b pair ha var t
  let d := shortCost pulseStar M + omissionWeight S
  let H := d + log (2+|t|)
  have hd : 0 ≤ d := add_nonneg (shortCost_nonneg ..) (omissionWeight_nonneg _)
  have h1 : 1 ≤ 2*H := by unfold H; linarith [log_low t]
  have hh : 0 ≤ H := by linarith
  have e (x) : |r (x+t)| ≤ K * (3*H) * (1+|x|)^1 := by
    rw [pow_one,mul_assoc]
    refine (bound pair ha var _).trans (mul_le_mul_of_nonneg_left ?_ hK)
    change d + _ ≤ _
    unfold H
    nlinarith [log_translate_le x t,mul_nonneg hd (abs_nonneg x)]
  have := pair.growth.hasTemperateGrowth_log
  exact ⟨(bound pair ha var _).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hh),
    (unit pair.represents e).trans (ENNReal.ofReal_le_ofReal (calc
      _ ≤ U * (2*H + K * (3*H)) :=
        mul_le_mul_of_nonneg_left (add_le_add_left (ha.trans h1) _) hU
      _ = U * (2+3*K) * H := by ring
      _ ≤ C * H := mul_le_mul_of_nonneg_right (le_max_right ..) hh))⟩

/-- Absolute growth constant. -/
def costBound := hasCostBounds_exists.choose

lemma costBound_spec : HasCostBounds costBound := hasCostBounds_exists.choose_spec

lemma omissionWeight_eq (S) :
    omissionWeight S = ∑' p : S, log (p.val.val) / √(p.val.val : ℝ) := by
  refine tsum_congr (fun p => ?_)
  have hp : 0 < (p.val.val : ℝ) := by exact_mod_cast p.val.property.pos
  rw [primeWeight,primeTime_one,logPrime,Real.sqrt_eq_rpow,rpow_def_of_pos hp,neg_div,
    exp_neg,mul_one_div,div_eq_mul_inv (log _) (exp _)]

variable [OpensMeasurableSpace G]

lemma HasResidualLaw.beta_oscillation {ω} (hw : HasResidualLaw S h ω)
    (hs : IsSparse S) (ρ) :
    HasBetaVariation S (fun x => charMoment (ω x) ρ) (modeResidual S h ρ) :=
  letI := hw.prob
  ⟨hs, measurable_charMoment .., fun _ => norm_charMoment_le _ _, hw.variation ρ⟩

/-- P1 modes:growth (bounds hold even for the trivial mode). -/
lemma IsSpectrum.cost_bounds (hs : IsSpectrum S h) (ρ) (t : ℝ) :
    |modeResidual S h ρ t| ≤ costBound * (modeCost S h ρ + omissionWeight S + log (2+|t|)) ∧
    modeMeasure S h ρ (Icc (t-1) (t+1)) ≤
      ENNReal.ofReal (costBound * (modeCost S h ρ + omissionWeight S + log (2+|t|))) := by
  obtain ⟨ω,hw⟩ := hs.residual
  exact costBound_spec.bounds (hs.pair ρ) (by unfold poleCoeff; split <;> norm_num)
    (hw.beta_oscillation hs.sparse ρ) t

end OAI.NumberTheory.Langlands.ArithmeticIntersections
