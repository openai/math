module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModeTensor
public import OAI.Analysis.Langlands.Frobenius
import OAI.NumberTheory.Langlands.ShortGap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ResolverClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.CentralMeasure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Pulse
import OAI.NumberTheory.Langlands.UOpsOps
import OAI.NumberTheory.Langlands.FRep.FRepClassSimple
import OAI.Analysis.Langlands.IsSignal.SignalBasic
import OAI.Analysis.Langlands.FourierBasic
import OAI.NumberTheory.Langlands.PrimeBasic
import OAI.NumberTheory.Langlands.PrimeSummable

/-!
P1, short intervals and tensor products: a consolidated readout,
including convergence clauses.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands MeasureTheory.Langlands

open _root_.MeasureTheory Set
open scoped Frobenius ComplexConjugate

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]

section
variable (S : Set Nat.Primes) (h : Nat.Primes → Measure G)

/-- The resolvent conclusion at B. -/
def ResolverAt (B : ℝ → ℝ) : Prop :=
  let D := fun ρ => shortCoeff (modeMeasure S h ρ) (poleCoeff ρ) B
  (∀ t : ℝ, LaplaceIntegrable (fun x => (B x : ℂ)) (Complex.I * t)) ∧
  (∀ ρ, Integrable (shortPower B) (modeMeasure S h ρ)) ∧
  Integrable (fun x => Real.exp (x / 2) * B x) ∧
  Integrable (fun x => Real.exp (-x / 2) * B x) ∧
  (∀ ρ σ : UDual G, (∀ g, conj (ρ.char g) = σ.char g) → D ρ = D σ) ∧
  (∀ ρ, D 1 ≤ D ρ) ∧
  ∀ a > |D 1|, ∃ μ : Measure G, IsProbabilityMeasure μ ∧ IsCentralMeasure μ ∧
    mapOrZero (·⁻¹) μ = μ ∧ ∀ ρ : UDual G, Integrable (fun g => ρ.ρ g) μ ∧
      0 < a + D ρ ∧
      ∫ g, ρ.ρ g ∂μ = (((a + D 1)/(a + D ρ) : ℝ) : ℂ) • 1

structure ResolverReadout : Prop where
  smooth {B : ℝ → ℝ} :
    0 ≤ B → ContDiff ℝ 1 B → HasCompactSupport B →
    Metric.diam (tsupport B) < Real.log 2 →
    ResolverAt S h B
  bars (ρ : UDual G) : ∃ σ : UDual G, ∀ g, conj (ρ.char g) = σ.char g
  pulse_convolution (n : ℕ) (x : ℝ) :
    Integrable (fun y => pulsePow 1 (1/100) n y * pulse 1 (1/100) (x-y))
  star : ResolverAt S h pulseStar
  costStar_conv : Integrable (shortPower pulseStar) (spectralMeasure ∅ 1 1)
  costStar_eq : modeCost S h 1 = costStar + shortPole pulseStar
  bound_nonneg : 0 ≤ costBound
  mode_nonneg (ρ) : 0 ≤ modeCost S h ρ
  omission : HasSum (fun p : S => Real.log (p.val.val) / √(p.val.val : ℝ)) (omissionWeight S)
  omission_conv : Summable (fun p : S => primeWeight (p,1))
  growth (ρ) (t : ℝ) :
    let bound := costBound * (modeCost S h ρ + omissionWeight S + Real.log (2 + |t|))
    |modeResidual S h ρ t| ≤ bound ∧
    modeMeasure S h ρ (Icc (t-1) (t+1)) ≤ ENNReal.ofReal bound
  local_growth (ρ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ T,
    (∀ t ∈ Icc T (T+1), |modeResidual S h ρ t| ≤ K * Real.log (2 + |T|)) ∧
    modeMeasure S h ρ (Icc T (T+1)) ≤ ENNReal.ofReal (K * Real.log (2 + |T|))
  delta_one : modeDelta S h 1 = 0
  delta_eq (ρ) : ρ ≠ 1 → modeDelta S h ρ = modeCost S h ρ - costStar
  delta_nonneg (ρ) : 0 ≤ modeDelta S h ρ
  triangle (ρ σ θ : UDual G) : 0 < (ρ.val * σ.val).mult θ →
    let d := fun τ => √(modeDelta S h τ)
    |d ρ - d σ| ≤ d θ ∧ d θ ≤ d ρ + d σ
  tensor (ρ σ θ : UDual G) : ρ ≠ 1 → σ ≠ 1 → θ ≠ 1 → ρ.val * σ.val = θ.val →
    modeCost S h θ ≤ 2 * (modeCost S h ρ + modeCost S h σ) - 3 * costStar ∧
    ((∀ g, (σ.char g).im = 0) → |modeCost S h θ - modeCost S h σ| ≤ modeDelta S h ρ)

end

variable [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {S : Set Nat.Primes} {h : Nat.Primes → Measure G}

lemma IsSpectrum.resolverAt (hs : IsSpectrum S h) {B} (hb : ShortTest B) :
    ResolverAt S h B := by
  let D := fun ρ => shortCoeff (modeMeasure S h ρ) (poleCoeff ρ) B
  have hh : HasResolvent D (D 1) := by
    unfold D
    rw [poleCoeff_one, hs.modeMeasure_one]
    exact hs.resolvent B hb
  have hw (f : ℝ → ℝ) (hf : Continuous f) : Integrable (fun x => f x * B x) :=
    (hb.signal.continuous_mul hf).integrable
  refine ⟨fun _ => (laplaceIntegrable_I_mul _).mpr hb.intC,
    fun ρ => hb.power_integrable (hs.pair ρ).growth,
    hw (fun x => Real.exp (x / 2)) (by fun_prop),
    hw (fun x => Real.exp (-x / 2)) (by fun_prop),
    fun _ _ e => shortCoeff_conj B e (hs.reflection _ _ e), hh.le, ?_⟩
  intro a ha
  change |D 1| < a at ha
  obtain ⟨μ,hp,hc,hi,hw⟩ := hh.exists_measure a ha
  refine ⟨μ,hp,hc,hi,fun ρ => ⟨ρ.integrable_ρ μ, ?_, ?_⟩⟩
  · change 0 < a + D ρ
    linarith [hh.le ρ, neg_abs_le (D 1)]
  · rw [hc.integral_ρ, hw]

open Real in
private lemma bump_bound {D : ℝ} (hd : 0 ≤ D)
    {c : ℝ} (hc : 0 ≤ c) {T t : ℝ} (ht : t ∈ Icc T (T+1)) :
    c * (D + log (2 + |t|)) ≤ c * (D / log 2 + 2) * log (2 + |T|) := by
  rw [mul_assoc, add_mul]
  apply mul_le_mul_of_nonneg_left _ hc
  have l : log 2 ≤ log (2 + |T|) := log_le_log (by norm_num) (by simp)
  apply add_le_add
  · rw [div_mul_eq_mul_div, le_div_iff₀ (log_pos (by norm_num))]
    gcongr
  · calc
      _ ≤ log (2 * (2 + |T|)) := log_le_log (by positivity) (by
        cases le_total 0 t with
        | inl h => rw [abs_of_nonneg h]; linarith [ht.2, le_abs_self T, abs_nonneg T]
        | inr h => rw [abs_of_nonpos h]; linarith [ht.1, neg_abs_le T, abs_nonneg T])
      _ ≤ _ := by rw [log_mul (by norm_num) (by positivity)]; linarith

private lemma pulse_conv (r u : ℝ) (n : ℕ) (x : ℝ) :
    Integrable (fun y => pulsePow r u n y * pulse r u (x-y)) := by
  have hi := pulsePow_integrable r u n
  refine (hi.norm.mul_const (Real.exp (|r| * u))).mono' (hi.1.mul
    ((pulse_measurable ..).comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
    (ae_of_all _ (fun y => ?_))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (pulse_bound ..) (norm_nonneg _)

open Real in
private lemma weight_conv (hs : IsSparse S) :
    HasSum (fun p : S => log (p.val.val) / √(p.val.val : ℝ)) (omissionWeight S) := by
  have e (p : S) : primeWeight (p,1) = log (p.val.val) / √(p.val.val : ℝ) := by
    have hp : 0 < (p.val.val : ℝ) := by exact_mod_cast p.val.property.pos
    rw [primeWeight, primeTime_one, logPrime, Real.sqrt_eq_rpow,
      rpow_def_of_pos hp, neg_div, exp_neg, mul_one_div, div_eq_mul_inv (log _) (exp _)]
  simp_rw [← e]
  exact hs.summable_primeWeight_first.hasSum

/-- The short-interval resolvent lemma, the absolute growth bounds, and
the tensor inequalities of P1. -/
theorem IsSpectrum.resolverReadout (hs : IsSpectrum S h) : ResolverReadout S h where
  smooth nn cont compact diam := hs.resolverAt (shortTest_of_smooth nn cont compact diam)
  bars ρ := by
    have sim : ρ.val.dual.Simple := by
      rw [← URep.Class.simple_toClass, URep.Class.toClass_dual, FRep.Class.simple_dual,
        URep.Class.simple_toClass]
      exact ρ.simple
    exact ⟨⟨ρ.val.dual,sim⟩, fun g => ((ρ.val.char_dual g).trans (ρ.val.char_inv g)).symm⟩
  pulse_convolution := pulse_conv _ _
  star := hs.resolverAt pulseStar_shortTest
  costStar_conv := by
    rw [← hs.scalar.measure_absolute hs.sparse, ← hs.modeMeasure_one]
    exact pulseStar_shortTest.power_integrable (hs.pair 1).growth
  costStar_eq := hs.modeCost_one
  bound_nonneg := costBound_spec.nonneg
  mode_nonneg := modeCost_nonneg S h
  omission := weight_conv hs.sparse
  omission_conv := hs.sparse.summable_primeWeight_first
  growth := hs.cost_bounds
  local_growth ρ := by
    let D := modeCost S h ρ + omissionWeight S
    have hd : 0 ≤ D := add_nonneg (modeCost_nonneg ..) (omissionWeight_nonneg _)
    have hc := costBound_spec.nonneg
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine ⟨costBound * (D / Real.log 2 + 2), by positivity, fun T =>
      ⟨fun t ht => (hs.cost_bounds ρ t).1.trans (bump_bound hd hc ht), ?_⟩⟩
    refine (measure_mono ?_).trans ((hs.cost_bounds ρ T).2.trans
      (ENNReal.ofReal_le_ofReal (bump_bound hd hc ⟨le_rfl,by linarith⟩)))
    exact Icc_subset_Icc (by linarith) le_rfl
  delta_one := hs.modeDelta_one
  delta_eq _ := modeDelta_eq S h
  delta_nonneg := hs.modeDelta_nonneg
  triangle _ _ _ := hs.delta_triangle
  tensor _ _ _ hx hy ht e :=
    ⟨hs.cost_tensor hx hy ht e, hs.cost_tensor_real hy ht e⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections
