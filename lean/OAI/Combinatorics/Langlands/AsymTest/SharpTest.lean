module

public import OAI.Combinatorics.Langlands.AsymTest
public import OAI.NumberTheory.Langlands.RankedLimit
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Group.ContinuousDiv

/-!
# Sharp finite test estimates imply sections

Suppose every batch has joint rank bounded below by a target rank
minus the sum of costs (lower bound); and this target is approached,
to any requested precision, by arbitrarily thin batches of bounded
total weight (upper bound); costs negligible relative to weights on
thin tests. Then there's a certified section of precisely that rank.
As in Paper 1 (`transfer:kernel`), concatenate batches to estimate
rank distances. Here we carry this out by a quantitative bound
`SharpResult.distance` valid for all batches.
-/

@[expose] public section

noncomputable section

namespace OAI.Combinatorics.Langlands.AsymTest

open NumberTheory.Langlands

open Filter
open scoped Topology RankMetric

variable {P Z L : Type*} [CompleteLattice L] [Ranked L]

/-- Finite test inputs. -/
structure Sharp (T : AsymTest P Z L) (cost : P → ℝ) (r : ℝ) : Prop where
  small : ∀ ε > (0 : ℝ), ∀ᶠ p in T.thin, cost p ≤ T.weight p * ε
  lower (a : Batch P Z) : r - a.sum cost ≤ rk (T.meet a)
  upper : ∀ ε > (0 : ℝ), ∃ B > (0 : ℝ), ∀ U ∈ T.thin,
    ∃ a : Batch P Z, (∀ i, a.p i ∈ U) ∧ a.sum T.weight ≤ B ∧ rk (T.meet a) ≤ r + ε

/-- Section output. -/
structure SharpResult (T : AsymTest P Z L) (cost : P → ℝ) (r : ℝ) (x : L) : Prop where
  section_prop : T.Section x
  approx : T.Approx x
  rank : rk x = r
  gap_test (p : P) (z : Z) : gap x (T.test p z) ≤ cost p

variable {T : AsymTest P Z L} {cost : P → ℝ} {r : ℝ} {x y : L}

lemma SharpResult.section_iff (h : SharpResult T cost r x) :
    T.Section y ↔ y ≤ x :=
  ⟨fun hy => hy.le h.approx, h.section_prop.of_le⟩

lemma SharpResult.gap_meet (h : SharpResult T cost r x) (a : Batch P Z) :
    gap x (T.meet a) ≤ a.sum cost :=
  (gap_iInf_right_finite ..).trans (Finset.sum_le_sum fun _ _ => h.gap_test ..)

/-- Every batch nearly optimal and with low total cost represents a cut near the section. -/
lemma SharpResult.distance (h : SharpResult T cost r x) (a : Batch P Z) :
    rdist x (T.meet a) ≤ rk (T.meet a) - r + 2 * a.sum cost := by
  have hg := h.gap_meet a
  rw [rdist, gap, gap, inf_comm (T.meet a)]
  rw [gap] at hg
  linarith only [hg, h.rank]

namespace Batch

/-- Single test. -/
def single (p : P) (z : Z) : Batch P Z where
  I := Unit
  p _ := p
  z _ := z

/-- Concatenation. -/
def join (a b : Batch P Z) : Batch P Z where
  I := a.I ⊕ b.I
  p := Sum.elim a.p b.p
  z := Sum.elim a.z b.z

set_option backward.isDefEq.respectTransparency.types false in
@[simp] lemma sum_single (p : P) (z : Z) (f : P → ℝ) :
    (single p z).sum f = f p := by simp [sum, single]

@[simp] lemma sum_join (a b : Batch P Z) (f : P → ℝ) :
    (a.join b).sum f = a.sum f + b.sum f := by
  exact Fintype.sum_sum_type (fun i => f (Sum.elim a.p b.p i))

end Batch

omit [Ranked L] in
@[simp] lemma meet_single (T : AsymTest P Z L) (p : P) (z : Z) :
    T.meet (.single p z) = T.test p z := by simp [meet, Batch.single]

omit [Ranked L] in
@[simp] lemma meet_join (T : AsymTest P Z L) (a b : Batch P Z) :
    T.meet (a.join b) = T.meet a ⊓ T.meet b := by
  exact iInf_sum (f := fun i => T.test (Sum.elim a.p b.p i) (Sum.elim a.z b.z i))

namespace Sharp

variable (h : T.Sharp cost r)
include h

lemma near {ε : ℝ} (hε : 0 < ε) : ∃ B > (0 : ℝ), ∀ U ∈ T.thin,
    ∃ a : Batch P Z, (∀ i, a.p i ∈ U) ∧ a.sum T.weight ≤ B ∧
      a.sum cost ≤ ε ∧ rk (T.meet a) ≤ r + ε := by
  obtain ⟨B, hB, ha⟩ := h.upper ε hε
  refine ⟨B, hB, fun U hU => ?_⟩
  have he := div_pos hε hB
  obtain ⟨a, hp, hw, hr⟩ := ha _ (inter_mem hU (h.small _ he))
  refine ⟨a, fun i => (hp i).1, hw, ?_, hr⟩
  calc
    _ ≤ a.sum T.weight * (ε/B) := by
      rw [Batch.sum, Batch.sum, Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => (hp i).2
    _ ≤ B * (ε/B) := mul_le_mul_of_nonneg_right hw he.le
    _ = ε := mul_div_cancel₀ _ hB.ne'

lemma gap_pair (a b : Batch P Z) :
    gap (T.meet a) (T.meet b) ≤ rk (T.meet a) - r + a.sum cost + b.sum cost := by
  have hl := h.lower (a.join b)
  rw [Batch.sum_join, meet_join] at hl
  rw [gap]
  linarith only [hl]

/-- Limit of efficient batches, with a comparison against each batch. -/
lemma exists_witness [RankCC L] :
    ∃ x : L, rk x = r ∧ ∀ a : Batch P Z, gap x (T.meet a) ≤ a.sum cost := by
  let := Ranked.metricSpace L
  obtain ⟨e, he, hpos, he0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hex (n : ℕ) :
      ∃ a : Batch P Z, a.sum cost ≤ e n ∧ rk (T.meet a) ≤ r + e n := by
    obtain ⟨_, _, ha⟩ := h.near (hpos n)
    obtain ⟨a, _, _, ha'⟩ := ha _ univ_mem
    exact ⟨a, ha'⟩
  choose a hc hr using hex
  have hseq : CauchySeq (fun n => T.meet (a n)) := by
    apply cauchySeq_of_le_tendsto_0 (fun n => 6 * e n)
    · intro i j n hi hj
      rw [dist_eq_rdist, rdist]
      linarith only [h.gap_pair (a i) (a j), h.gap_pair (a j) (a i),
        hc i, hc j, hr i, hr j, he.antitone hi, he.antitone hj]
    · simpa only [mul_zero] using he0.const_mul 6
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hseq
  refine ⟨x, ?_, fun b => ?_⟩
  · have ht := (continuous_rk.tendsto x).comp hx
    apply le_antisymm
    · simpa only [add_zero] using
        le_of_tendsto_of_tendsto' ht (he0.const_add r) hr
    · simpa only [sub_zero] using
        le_of_tendsto_of_tendsto' (he0.const_sub r) ht
          (fun n => (sub_le_sub le_rfl (hc n)).trans (h.lower (a n)))
  · have ht : Tendsto (fun n => gap (T.meet (a n)) (T.meet b)) atTop (𝓝 (gap x (T.meet b))) :=
      (continuous_gap.tendsto _).comp (hx.prodMk_nhds tendsto_const_nhds)
    have hs : Tendsto (fun n => e n + e n + b.sum cost) atTop (𝓝 (b.sum cost)) := by
      simpa only [zero_add] using (he0.add he0).add_const (b.sum cost)
    refine le_of_tendsto_of_tendsto' ht hs fun n => (h.gap_pair _ _).trans ?_
    linarith only [hc n, hr n]

/-- Sharp test bounds determine a section. -/
theorem exists_result [RankCC L] : ∃ x, SharpResult T cost r x := by
  obtain ⟨x, hr, hg⟩ := h.exists_witness
  have ht (p z) : gap x (T.test p z) ≤ cost p := by simpa using hg (.single p z)
  refine ⟨x, ?_, ?_, hr, ht⟩
  · exact fun ε hε => (h.small ε hε).mono fun p hp z => (ht p z).trans hp
  · intro ε hε
    obtain ⟨B, hB, ha⟩ := h.near (show 0 < ε / 3 from div_pos hε (by norm_num))
    refine ⟨B, hB, fun U hU => ?_⟩
    obtain ⟨a, hp, hw, hc, hr'⟩ := ha _ hU
    refine ⟨a, hp, hw, ?_⟩
    specialize hg a
    rw [gap] at hg
    rw [rdist, gap, gap, inf_comm (T.meet a)]
    linarith only [hg, hr, hc, hr']

end Sharp
end OAI.Combinatorics.Langlands.AsymTest
