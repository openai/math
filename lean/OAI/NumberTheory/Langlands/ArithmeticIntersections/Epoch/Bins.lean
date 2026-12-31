module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.EpochWire.Criteria
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CellOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HorizonBin
import Mathlib.NumberTheory.Chebyshev

/-!
# Horizon bins

For a cell in the inverse-shift variable and separation n, we look at the
corresponding evaluation masks on retained primes.

* They're nonempty on finitely many primes, and for distant enough separations
  the prime ranges are disjoint.
* The total weight (sum of mask probability times δ) tends to the cell area,
  by the horizon law.
* An error of O(exp(-n)) per such prime contributes o(1) in total. For the latter
  we just use Chebyshev's upper bound.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch

open Packet EpochWire Filter _root_.MeasureTheory TimeGroup
open scoped Topology

variable {R : Arith} {P : PrimePlaces R}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

variable (m : PrimeMotion P G) (b : Cell G)

private theorem mask_bound :
    ∃ u v : ℝ, ∀ n p, (mask m b n p).Nonempty → u ≤ logPrime p - n ∧ logPrime p - n ≤ v := by
  let t : TimeGroup G → ℝ := fun z => z.1.toAdd
  have ht : Continuous t := by unfold t; fun_prop
  obtain ⟨u, hu⟩ := b.check.isCompact.bddBelow_image ht.continuousOn
  obtain ⟨v, hv⟩ := b.check.isCompact.bddAbove_image ht.continuousOn
  refine ⟨u,v,?_⟩
  rintro n p ⟨ω, hω⟩
  have : logPrime p - n ∈ t '' closure b.check.set :=
    ⟨(_, m.h p ω), subset_closure hω, rfl⟩
  exact ⟨hu this, hv this⟩

theorem mask_finite (n : ℝ) :
    {p : m.retained | (mask m b n p).Nonempty}.Finite := by
  obtain ⟨u,v,h⟩ := mask_bound m b
  refine ((finite_logPrime_le (v+n)).preimage Subtype.val_injective.injOn).subset ?_
  exact fun p hp => sub_le_iff_le_add.mp (h n p hp).2

theorem mask_separate (b' : Cell G) :
    ∃ D : ℝ, ∀ n₁ n₂, D < n₂ - n₁ → ∀ p, Disjoint (mask m b n₁ p) (mask m b' n₂ p) := by
  obtain ⟨_,v,hv⟩ := mask_bound m b
  obtain ⟨u,_,hu⟩ := mask_bound m b'
  refine ⟨v-u, fun n₁ n₂ h p => Set.disjoint_left.mpr fun ω h1 h2 => ?_⟩
  linarith [(hv n₁ p ⟨ω,h1⟩).2, (hu n₂ p ⟨ω,h2⟩).1]

theorem mask_measurable (n : ℝ) (p : Nat.Primes) (h : Measurable (m.h p)) :
    MeasurableSet (mask m b n p) :=
  b.check.jordanSet.measurableSet.preimage (measurable_const.prodMk h)

theorem bin_weight [T2Space G] [SecondCountableTopology G]
    (hm : ∀ p ∈ m.retained, Measurable (m.h p)) (hh : m.Horizon) :
    Tendsto (fun n => ∑ᶠ p : m.retained, deltaPrime p * (P.law p).real (mask m b n p))
      atTop (𝓝 b.area) := by
  have hb := b.check.jordanSet
  rw [← b.area_check]
  refine (HorizonLaw.bin hh hb.measurableSet b.check.isCompact hb.measure_frontier).congr ?_
  intro n
  let f (p : Nat.Primes) := deltaPrime p * (P.law p).real (mask m b n p)
  have hf : Function.HasFiniteSupport (fun p : m.retained => f p) := by
    refine (mask_finite m b n).subset fun p hp => ?_
    by_contra! he
    apply hp
    simp [f, Set.not_nonempty_iff_eq_empty.mp he]
  rw [← tsum_eq_finsum (L := .unconditional _) hf, tsum_subtype _ f]
  apply tsum_congr
  intro p
  by_cases h : p ∈ m.retained
  · rw [Set.indicator_of_mem h, m.measure_of_mem h, m.law_eq_map p (hm p h).aemeasurable, measureReal_def,
        Measure.map_apply (hm p h)]
    · rfl
    · exact hb.measurableSet.preimage (measurable_const.prodMk measurable_id)
  · simp [m.measure_of_notMem h, h]

private theorem count :
    Tendsto (fun n => ((mask_finite m b n).toFinset.card : ℝ) * Real.exp (-n))
      atTop (𝓝 0) := by
  obtain ⟨_,v,hv⟩ := mask_bound m b
  have h1 : Tendsto (fun n : ℝ => v+n) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_id
  let c := Real.log 4 + 1
  have h2 : Tendsto (fun n => c * Real.exp v / (v+n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h1
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ h2
  filter_upwards [(Real.tendsto_exp_atTop.comp h1).eventually
      (Chebyshev.eventually_primeCounting_le zero_lt_one)] with n hn
  simp only [Function.comp_apply, Real.log_exp] at hn
  have hc : (mask_finite m b n).toFinset.card ≤ Nat.primeCounting ⌊Real.exp (v+n)⌋₊ := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    apply Finset.card_le_card_of_injOn (fun p => (p.val : ℕ)) _ (by
      intro p _ q _ h; exact Subtype.ext (Subtype.ext h))
    intro p hp
    refine Nat.mem_primesLE.mpr ⟨Nat.le_floor ?_, p.val.prop⟩
    rw [← exp_logPrime]
    exact Real.exp_le_exp.mpr (sub_le_iff_le_add.mp
      (hv n p ((mask_finite m b n).mem_toFinset.mp hp)).2)
  refine (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hc).trans hn)
    (Real.exp_pos _).le).trans ?_
  rw [div_mul_eq_mul_div, mul_assoc, ← Real.exp_add, add_neg_cancel_right]

variable {m b}

/-- Uniform negligibility after height normalization. -/
theorem budget_small {Q : EpochWire R G} {d : ℝ} {X Y : ℝ → ℝ → Q.bundle.Cut}
    (h : Q.Budget m b d X Y) :
    ∃ r : ℝ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ t : ℝ,
      Real.exp (-t) * (∑ᶠ p : m.retained, gap P p (mask m b n p)
        (d * (Real.exp t * deltaPrime p)) Q.bundle (X n t) (Y n t)) ≤ r n := by
  obtain ⟨C,h⟩ := h
  have ht := (count m b).const_mul C
  rw [mul_zero] at ht
  refine ⟨_, ht, ?_⟩
  filter_upwards [h] with n hn t
  let f (p : m.retained) := gap P p (mask m b n p)
    (d * (Real.exp t * deltaPrime p)) Q.bundle (X n t) (Y n t)
  let s := (mask_finite m b n).toFinset
  have hf : Function.support f ⊆ s := by
    intro p hp
    apply (mask_finite m b n).mem_toFinset.mpr
    by_contra he
    apply hp
    simp [f, Set.not_nonempty_iff_eq_empty.mp he, gap]
  rw [finsum_eq_sum_of_support_subset f hf]
  calc
    _ ≤ Real.exp (-t) * (∑ _p ∈ s, C * Real.exp (t-n)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => hn p p.property t)
        (Real.exp_pos _).le
    _ = C * (s.card * Real.exp (-n)) := by
      rw [Finset.sum_const, nsmul_eq_mul, show -n = -t + (t-n) by ring, Real.exp_add]
      ring

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch
