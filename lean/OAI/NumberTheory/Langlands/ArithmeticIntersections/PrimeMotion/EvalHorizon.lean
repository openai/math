module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.IsLevel
import OAI.NumberTheory.Langlands.Horizon

/-!
# The horizon law, via evaluations

Well-definedness of sums and integrals in the level condition.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion

open Filter Topology _root_.MeasureTheory TimeGroup

variable {R : Arith} {P : PrimePlaces R}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G]
    (m : PrimeMotion P G) {f : TimeGroup G → ℝ}

open Classical in
/-- Term in the evaluation form of the horizon law; zero on omitted primes. -/
def evalTerm (f : TimeGroup G → ℝ) (y : ℝ) (p : Nat.Primes) : ℝ :=
  if p ∈ m.retained then deltaPrime p *
    ∫ e, f (Multiplicative.ofAdd (logPrime p - y), m.h p e) ∂P.law p
  else 0

theorem horizon_integrable (h : Continuous f) (hc : HasCompactSupport f) :
    Integrable f (kappa G) :=
  h.integrable_of_hasCompactSupport hc

theorem evalTerm_integrable (h : Continuous f) (y : ℝ) (p : Nat.Primes)
    (hm : Measurable (m.h p)) :
    Integrable (fun e => f (Multiplicative.ofAdd (logPrime p - y), m.h p e))
      (P.law p) :=
  ((h.comp (continuous_const.prodMk continuous_id')).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).comp_measurable hm


theorem prime_integrable (h : Continuous f) (y : ℝ) (p : Nat.Primes) :
    Integrable (fun g => f (Multiplicative.ofAdd (logPrime p - y), g)) (m.measure p) :=
  (h.comp (continuous_const.prodMk continuous_id')).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

omit [Group G] [IsCompactLie G] in
theorem evalTerm_hasSum (hm : ∀ p, Measurable (m.h p)) (h : Continuous f)
    (hc : HasCompactSupport f) (y : ℝ) :
    HasSum (m.evalTerm f y) (horizonSum m.measure f y) := by
  have : m.evalTerm f y = horizonTerm m.measure f y := by
    funext p
    unfold evalTerm horizonTerm
    split_ifs with hp
    · rw [measure_of_mem _ hp, law_eq_map _ p (hm p).aemeasurable, integral_map (hm p).aemeasurable]
      exact (h.comp (continuous_const.prodMk continuous_id')).aestronglyMeasurable
    · rw [measure_of_notMem _ hp, integral_zero_measure, mul_zero]
  rw [this]
  exact hasSum_horizonTerm hc y

theorem horizon_iff_eval (hm : ∀ p, Measurable (m.h p)) :
    m.Horizon ↔ ∀ f : TimeGroup G → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun y => ∑' p, m.evalTerm f y p) atTop
        (𝓝 (∫ z, f z ∂kappa G)) := by
  refine forall_congr' fun f => forall_congr' fun h => forall_congr' fun hc => ?_
  simp only [(m.evalTerm_hasSum hm h hc _).tsum_eq]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion
