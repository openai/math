module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelGerm
import OAI.NumberTheory.Langlands.Horizon
import Mathlib.NumberTheory.Chebyshev

/-!
A discard criterion uniform in finite prime subsets.
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ReturnGerm

open MeasureTheory.Langlands

open _root_.MeasureTheory Filter Real
open scoped Topology

variable {α : Type*} [HasPrimeEvals α] {P : α} (γ : ReturnGerm P)

private lemma strip_bound (t : ℝ) (W : Finset Nat.Primes)
    (h : ∀ p ∈ W, |logPrime p - t| ≤ 1) :
    ∑ p ∈ W, deltaPrime p ≤ log 4 * exp 2 := by
  apply le_of_mul_le_mul_right _ (exp_pos (t - 1))
  rw [Finset.sum_mul, mul_assoc, ← exp_add, show 2 + (t - 1) = t + 1 by ring]
  refine le_trans (b := ∑ p ∈ W, logPrime p) (Finset.sum_le_sum ?_) ?_
  · intro p hp
    calc
      _ ≤ deltaPrime p * exp (logPrime p) := by
        apply mul_le_mul_of_nonneg_left _ (deltaPrime_pos p).le
        exact exp_le_exp.mpr (by linarith [(abs_le.mp (h p hp)).1])
      _ = _ := by
        rw [deltaPrime, exp_logPrime, div_mul_cancel₀]
        exact_mod_cast p.prop.pos.ne'
  apply le_trans _ (Chebyshev.theta_le_log4_mul_x (exp_pos _).le)
  have e : (∑ p ∈ W, logPrime p) = ∑ n ∈ W.image Subtype.val, log (n : ℝ) := by
    erw [Finset.sum_image Subtype.val_injective.injOn]
    rfl
  rw [e]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hn
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨p.prop.pos, Nat.le_floor ?_⟩, p.prop⟩
    erw [← exp_logPrime]
    exact exp_le_exp.mpr (by linarith [(abs_le.mp (h p hp)).2])
  · intro n hn _
    apply log_nonneg
    exact_mod_cast (Finset.mem_filter.mp hn).2.one_lt.le

private lemma embark (p : Nat.Primes) :
    MeasurableEmbedding (Sigma.mk p : _ → PPoint P) where
  injective := fun _ _ h => eq_of_heq (Sigma.mk.inj h).2
  measurable := by
    intro s hs
    exact (MeasurableSpace.measurableSet_iInf.mp hs) p
  measurableSet_image' := by
    intro s hs
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro q
    change MeasurableSet (Sigma.mk q ⁻¹' _)
    by_cases hp : p = q
    · subst q
      rw [Set.preimage_image_eq _ (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2)]
      exact hs
    have e : Sigma.mk q ⁻¹' (Sigma.mk p '' s) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_,_,h⟩ => hp (Sigma.mk.inj h).1
    rw [e]
    exact .empty

variable [ProbEvals P]

private lemma beta_cap (s : Set (PPoint P)) (d : ℝ)
    (h : ∀ W : Finset Nat.Primes, ∑ p ∈ W, deltaPrime p * (pLaw P p).real (Sigma.mk p ⁻¹' s) ≤ d) :
    pBeta P s ≤ ENNReal.ofReal d := by
  rw [pBeta, Measure.sum_apply_of_countable, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun W => le_trans ?_ (ENNReal.ofReal_le_ofReal (h W))
  rw [ENNReal.ofReal_sum_of_nonneg (fun p _ => mul_nonneg (deltaPrime_pos p).le measureReal_nonneg)]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [Measure.smul_apply, (embark p).map_apply, ENNReal.ofReal_mul (deltaPrime_pos p).le,
    measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact le_rfl

/-- Negligible primes plus vanishing mass on all other primes,
on each fixed-width strip around the horizon. -/
lemma strip_discard (good : (p : Nat.Primes) → PEval P p → Prop)
    (h : ∀ ε > (0 : ℝ), ∀ᶠ t in atTop, ∀ W : Finset Nat.Primes,
      (∀ p ∈ W, |logPrime p - t| ≤ 1 ∧ ε < (pLaw P p).real {e | ¬good p e}) →
      ∑ p ∈ W, deltaPrime p ≤ ε) :
    ∀ᶠ i in γ.filter, good i.2.1 i.2.2 := by
  classical
  suffices h' : ∀ᶠ i in γ.filter, |logPrime i.2.1 - (i.1 + γ.time)| ≤ 1 → good i.2.1 i.2.2 by
    filter_upwards [h', γ.tendsto_time.eventually
      (Metric.ball_mem_nhds γ.time zero_lt_one)] with i hi hi'
    rw [Real.dist_eq, pTime, sub_sub] at hi'
    exact hi hi'.le
  apply Eventually.filter_mono γ.good
  apply inMeasureFilter.eventually_iff.mpr
  change Tendsto _ (map Prod.fst γ.filter) (𝓝 0)
  rw [ENNReal.tendsto_nhds_zero]
  intro r hr
  obtain ⟨d,-,hd,hr'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hr
  rw [ENNReal.ofReal_pos] at hd
  let C := log 4 * exp 2
  have hc : 0 ≤ C := by unfold C; positivity
  let ε := d / (1 + C)
  have he : 0 < ε := by unfold ε; positivity
  rw [eventually_map]
  filter_upwards [(tendsto_atTop_add_const_right _ γ.time γ.tendsto_atTop).eventually (h ε he)]
    with i hi
  refine le_trans (beta_cap _ d ?_) hr'.le
  intro W
  let near (p : Nat.Primes) := |logPrime p - (i.1 + γ.time)| ≤ 1
  let high (p : Nat.Primes) := near p ∧ ε < (pLaw P p).real {e | ¬ good p e}
  suffices h' : (∑ p ∈ W, ((if high p then deltaPrime p else 0) +
      (if near p then deltaPrime p else 0) * ε)) ≤ d by
    refine le_trans (Finset.sum_le_sum ?_) h'
    intro p _
    change deltaPrime p * (pLaw P p).real {e | ¬ (near p → good p e)} ≤ _
    have hp := (deltaPrime_pos p).le
    by_cases hn : near p
    · simp only [hn, true_implies, ite_true]
      split
      · exact (mul_le_of_le_one_right hp measureReal_le_one).trans
          (le_add_of_nonneg_right (mul_nonneg hp he.le))
      · rename_i hx
        rw [zero_add]
        exact mul_le_mul_of_nonneg_left (le_of_not_gt fun h => hx ⟨hn,h⟩) hp
    · simp [high, hn]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_filter, ← Finset.sum_filter]
  exact (add_le_add
    (hi _ fun _ hp => (Finset.mem_filter.mp hp).2)
    (mul_le_mul_of_nonneg_right (strip_bound (i.1+γ.time) _ fun _ hp =>
      (Finset.mem_filter.mp hp).2) he.le)).trans_eq (by
        change ε + C * ε = d
        rw [← one_add_mul, mul_comm, div_mul_cancel₀]
        positivity)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ReturnGerm

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter Real

lemma strip_cover (bad : Nat.Primes → Prop) {δ : ℝ} (hd : 0 < δ)
    (h : ∀ ε > (0 : ℝ), ∀ᶠ t in atTop, ∀ W : Finset Nat.Primes,
      (∀ p ∈ W, |logPrime p - t| < δ ∧ bad p) → ∑ p ∈ W, deltaPrime p ≤ ε)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in atTop, ∀ W : Finset Nat.Primes,
      (∀ p ∈ W, |logPrime p - t| ≤ 1 ∧ bad p) → ∑ p ∈ W, deltaPrime p ≤ ε := by
  obtain ⟨s,-,hs,hcov⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).totallyBounded δ hd
  let N := hs.toFinset
  let r := ε / (N.card + 1)
  have hr : 0 < r := by unfold r; positivity
  filter_upwards [(eventually_all_finset N).mpr (fun a _ =>
    (tendsto_atTop_add_const_right _ a tendsto_id).eventually (h r hr))] with t ht W hW
  calc
    _ ≤ ∑ p ∈ W, ∑ a ∈ N, if |logPrime p - (t+a)| < δ then deltaPrime p else 0 := by
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨a,ha,ha'⟩ := Set.mem_iUnion₂.mp (hcov (abs_le.mp (hW p hp).1))
      rw [Metric.mem_ball, Real.dist_eq, sub_sub] at ha'
      have han : a ∈ N := hs.mem_toFinset.mpr ha
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ =>
        ite_nonneg (deltaPrime_pos p).le le_rfl) han)
      rw [ite_eq_left ha']
    _ ≤ ∑ _ ∈ N, r := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun a ha => ?_
      rw [← Finset.sum_filter]
      exact ht a ha _ fun p hp =>
        ⟨(Finset.mem_filter.mp hp).2, (hW p (Finset.mem_filter.mp hp).1).2⟩
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      refine le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hr.le) ?_
      rw [mul_comm, div_mul_cancel₀]
      positivity

end OAI.NumberTheory.Langlands.ArithmeticIntersections
