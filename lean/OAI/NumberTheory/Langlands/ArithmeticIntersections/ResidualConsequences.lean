module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.PairUnique
import OAI.NumberTheory.Langlands.ArithmeticIntersections.RawKernelMode
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BetaOsc
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.FullLaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ResidualInversion
import OAI.NumberTheory.Langlands.InvertsTest
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScalarNull
import OAI.NumberTheory.Langlands.ArithmeticIntersections.CentralMeasure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.CharMoment
import OAI.NumberTheory.Langlands.Beta

/-!
# Consequences and uniqueness of residual data
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands MeasureTheory.Langlands

open _root_.MeasureTheory Function Filter TimeGroup
open scoped ENNReal NNReal ComplexConjugate



open ProbabilityTheory
open scoped ContDiff Real

variable {S : Set Nat.Primes}

private theorem HasBetaVariation.pos_test {b : ℝ → ℂ} {r} (hb : HasBetaVariation S b r)
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hz : ∀ x, x ≤ 0 → f x = 0) :
    ∫ t, angFT f t * r t =
      2 * π * -(∫ x, f x * b x ∂betaMeasure S) := by
  have h := inversion_of_variation hb.sparse hb.measurable hb.bound hb.eq (inverts_test hf hc)
  have hneg : (∫ x, f (-x) * conj (b x) ∂betaMeasure S) = 0 := by
    rw [← integral_zero ℝ ℂ (μ := betaMeasure S)]
    apply integral_congr_ae
    filter_upwards [betaMeasure_ae_pos S] with x hx
    simp [hz (-x) (neg_nonpos.mpr hx.le)]
  simpa [hz 0 le_rfl, hneg] using h.2

theorem HasBetaVariation.unique {b c : ℝ → ℂ} {r} (hb : HasBetaVariation S b r)
    (hc : HasBetaVariation S c r) : b =ᵐ[betaMeasure S] c := by
  let w (x : ℝ) : ℂ := x * (Real.smoothTransition x : ℂ)
  have ws : ContDiff ℝ ∞ w :=
    Complex.ofRealCLM.contDiff.mul
      (Complex.ofRealCLM.contDiff.comp Real.smoothTransition.contDiff)
  have hi {b} (h : HasBetaVariation S b r) :
      Integrable (fun x => w x * b x) (betaMeasure S) := by
    apply hb.sparse.integrable_beta_id.mono
      ((ws.continuous.measurable.mul h.measurable).aestronglyMeasurable)
    filter_upwards with x
    change ‖w x * b x‖ ≤ ‖x‖
    rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (h.bound x)).trans ?_
    simp only [w, norm_mul, Complex.norm_real]
    apply mul_le_of_le_one_right (norm_nonneg _)
    rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one x
  have he : ∀ᵐ x ∂betaMeasure S, w x * b x = w x * c x := by
    apply ae_eq_of_integral_contDiff_smul_eq (hi hb).locallyIntegrable (hi hc).locallyIntegrable
    intro f hf hfc
    let g x := (f x : ℂ) * w x
    have hg : ContDiff ℝ ∞ g := hf.smul ws
    have hgc : HasCompactSupport g := hfc.smul_right
    have hz (x) (hx : x ≤ 0) : g x = 0 := by
      simp [g, w, Real.smoothTransition.zero_of_nonpos hx]
    have e := (hb.pos_test hg hgc hz).symm.trans (hc.pos_test hg hgc hz)
    have ne : 2 * (π : ℂ) ≠ 0 := mul_ne_zero (by simp) (by exact_mod_cast Real.pi_ne_zero)
    simpa only [Complex.real_smul, ← mul_assoc] using neg_injective (mul_left_cancel₀ ne e)
  filter_upwards [he, betaMeasure_ae_pos S] with x h hx
  exact mul_left_cancel₀ (mul_ne_zero (by exact_mod_cast hx.ne')
    (by exact_mod_cast (Real.smoothTransition.pos_of_pos hx).ne')) h

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

variable {h : Nat.Primes → Measure G}

theorem IsSpectrum.residual_reflect (s : IsSpectrum S h)
    (X Y : UDual G) (hc : ∀ g, conj (X.char g) = Y.char g) (t : ℝ) :
    modeResidual S h Y t = modeResidual S h X (-t) := by
  have hd : X.dim = Y.dim := by
    simpa [UDual.char, URep.char, UDual.dim] using hc 1
  have m (μ : Measure G) : conj (charMoment μ X) = charMoment μ Y := by
    rw [charMoment, map_div₀, ← integral_conj]
    simp [hc, hd, charMoment]
  have p : poleCoeff X = poleCoeff Y := by
    simpa [charMoment_haarProb] using m (haarProb G)
  have k := (s.pair X).reflect
  rw [p, show (fun q => conj (traceCoeff h X q)) = traceCoeff h Y from funext fun _ => m _] at k
  exact congrFun ((s.pair Y).unique k).2 t

variable {k : Kernel ℝ G}

omit [IsTopologicalGroup G] [CompactSpace G]

theorem HasResidualLaw.rate (hw : HasResidualLaw S h k) (hs : IsSparse S) (X) :
    HasBetaVariation S (fun x => charMoment (k x) X) (modeResidual S h X) :=
  letI := hw.prob
  ⟨hs, measurable_charMoment .., fun _ => norm_charMoment_le _ _, hw.variation X⟩

omit [BorelSpace G] in
/-- At the omitted time, use the central probability law there.
Each normalized character moment equals minus the η-atom divided by the weight. -/
theorem residual_atom (k : Kernel ℝ G) (X)
    (m : Nat.Primes × ℕ+) (hm : m.1 ∈ S) :
    charMoment (k (primeTime m)) X =
      -(∫ x in {primeTime m}, -charMoment (k x) X ∂betaMeasure S) / primeWeight m := by
  have ne : (primeWeight m : ℂ) ≠ 0 := by exact_mod_cast (primeWeight_pos m).ne'
  rw [integral_singleton, Measure.real, betaMeasure_singleton,
    primeMeasure_primeTime_of_mem hm, ENNReal.toReal_ofReal (primeWeight_pos _).le,
    Complex.real_smul, mul_neg, neg_neg, mul_comm, mul_div_cancel_right₀ _ ne]

theorem HasBetaVariation.integrable {b : ℝ → ℂ} {r} (hb : HasBetaVariation S b r) (t : ℝ) :
    Integrable (fun x : ℝ => (Complex.exp (-Complex.I * t * x) - 1) * b x) (betaMeasure S) :=
  integrable_betaOsc hb.sparse hb.measurable hb.bound _


/-- β is locally finite on positive reals. -/
theorem betaMeasure_lt_top (hs : IsSparse S) {K : Set ℝ}
    (hc : IsCompact K) (hp : K ⊆ Set.Ioi 0) : betaMeasure S K < ⊤ := by
  obtain rfl|hne := K.eq_empty_or_nonempty
  · simp
  obtain ⟨a,ha,hmin⟩ := hc.exists_isMinOn hne continuousOn_id
  exact lt_of_le_of_lt (measure_mono (fun _ hx => hmin hx))
    (hs.betaMeasure_Ici_lt_top (hp ha))

end OAI.NumberTheory.Langlands.ArithmeticIntersections
