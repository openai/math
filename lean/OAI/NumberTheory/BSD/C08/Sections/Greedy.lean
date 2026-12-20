module
public import OAI.NumberTheory.HeckeWeil.AR.Rank
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C08.Greedy

open HeckeWeil.AR Filter Topology

variable {L : Type*} [RankLat L]
variable (test : L → ℝ → Prop) (passes : L → Prop) (h : ℝ)

/-- The hypotheses needed; `passes` is the predicate on candidate solutions. -/
structure Bounds : Prop where
  candidate : ∃ X, passes X
  trivial (X : L) (hx : passes X) : ∃ J, test J 0 ∧ X ≤ J
  nonneg {J b} : test J b → 0 ≤ b
  inter {J b J' b'} : test J b → test J' b' → test (J ⊓ J') (b+b')
  lower {J b} : test J b → h ≤ len J + b
  /-- It suffices that leakage is bounded by any fixed multiple of the cost,
  plus the same multiple of the leakage of a given candidate solution. -/
  upper (X : L) (hx : passes X) (k : ℝ) (hk : 0 < k) (ε : ℝ) (he : 0 < ε) :
    ∃ δ > 0, ∀ J b, test J b →
      (∀ S c, test S c → gap J S ≤ k * (c + gap X S) + δ) →
      len J ≤ h + ε

variable {test passes h} (H : Bounds test passes h)
include H

private theorem approx (X : L) (hx : passes X) (ε : ℝ) (he : 0 < ε) :
    ∃ J b, test J b ∧ len J ≤ h + ε ∧ b ≤ ε ∧ gap X J ≤ ε := by
  let k := (total L + 1) / ε
  have hk : 0 < k := div_pos (add_pos_of_nonneg_of_pos (total_nonneg L) zero_lt_one) he
  obtain ⟨δ, hd, hupper⟩ := H.upper X hx k hk ε he
  -- Minimize this potential.
  let f (J : L) (b : ℝ) := len J + k * (b + gap X J)
  let s : Set ℝ := {r | ∃ J b, test J b ∧ r = f J b}
  obtain ⟨M,ht,hxm⟩ := H.trivial X hx
  have ht : f M 0 ∈ s := ⟨M, 0, ht, rfl⟩

  have hb : BddBelow s := by
    refine ⟨0, ?_⟩
    rintro _ ⟨J,b,hj,rfl⟩
    exact add_nonneg (len_nonneg J) (mul_nonneg hk.le (add_nonneg (H.nonneg hj) (gap_nonneg X J)))
  obtain ⟨_, ⟨J, b, hj, rfl⟩, hpay⟩ := exists_lt_of_csInf_lt ⟨_, ht⟩
    (lt_add_of_pos_right _ (lt_min zero_lt_one hd))
  have small : b + gap X J ≤ ε := by
    apply le_of_mul_le_mul_left _ hk
    have t := csInf_le hb ht
    have t := t.trans (show f M 0 ≤ total L from by
      simpa [f, gap_of_le hxm] using len_le_total M)
    have t2 : k * ε = total L + 1 := div_mul_cancel₀ _ he.ne'
    cash -zeta only [t, hpay, len_nonneg J, t2] unfold [f]
  refine ⟨J, b, hj, hupper J b hj ?_, ?_, ?_⟩
  · intro S c hs
    have t := csInf_le hb (show f (J ⊓ S) (b+c) ∈ s from
      ⟨_, _, H.inter hj hs, rfl⟩)
    have g : gap X (J ⊓ S) ≤ gap X J + gap X S := by
      simpa using gap_inf_le X X J S
    cash -zeta only [t, hpay, g, hk, gap_eq J S] unfold [f]
  · exact (le_add_of_nonneg_right (gap_nonneg X J)).trans small
  · exact (le_add_of_nonneg_left (H.nonneg hj)).trans small

/-- There is a universal solution of length `h`. Its leakage against any
test is bounded by the cost, and it is a limit of tests of vanishing cost. -/
theorem build :
    ∃ Y : L,
      len Y = h ∧ (∀ S c, test S c → gap Y S ≤ c) ∧
      (∀ X, passes X → X ≤ Y) ∧
      ∀ ε > 0, ∃ J b, test J b ∧ b ≤ ε ∧ dist J Y ≤ ε := by
  obtain ⟨X,hx⟩ := H.candidate
  obtain ⟨e, -, he, he0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose J b ht hl hb _ using fun n => approx H X hx (e n) (he n)
  -- Almost satisfying any test.
  have leak (n : ℕ) (S : L) (c : ℝ) (hs : test S c) :
      gap (J n) S ≤ c + 2 * e n := by
    cash only [H.lower (H.inter (ht n) hs), hl n, hb n, gap_eq (J n) S]
  have hc : CauchySeq J := by
    rw [Metric.cauchySeq_iff']
    intro ε he
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      (he0.eventually (gt_mem_nhds (show 0 < ε/6 by positivity)))
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_d1, d1_eq]
    have u : e N < ε/6 := hN N le_rfl
    have v : e n < ε/6 := hN n hn
    cash only [leak n _ _ (ht N), leak N _ _ (ht n), hb n, hb N, u, v]
  obtain ⟨Y,hy⟩ := cauchySeq_tendsto_of_complete hc

  have lenY : len Y = h := by
    apply le_antisymm
    · simpa using le_of_tendsto_of_tendsto' hy.len (he0.const_add h) hl
    · have hj (n : ℕ) : h ≤ len (J n) + e n :=
        (H.lower (ht n)).trans (by gcongr; exact hb n)
      simpa using le_of_tendsto_of_tendsto' tendsto_const_nhds (hy.len.add he0) hj
  have leakY (S : L) (c : ℝ) (hs : test S c) : gap Y S ≤ c := by
    simpa using le_of_tendsto_of_tendsto' (hy.gap tendsto_const_nhds)
      ((he0.const_mul 2).const_add c) (fun n => leak n S c hs)
  refine ⟨Y, lenY, leakY, ?_, ?_⟩
  · -- Every candidate is contained in `Y`.
    intro Z hz
    apply le_of_gap
    refine le_of_forall_pos_le_add fun ε he => ?_
    obtain ⟨S,c,hs,hr,hc,hz⟩ := approx H Z hz (ε/3) (by positivity)
    cash only [lenY, hr, leakY S c hs, hc, hz, gap_triangle Z S Y, gap_sub_rev S Y]
  · intro ε he
    obtain ⟨n,hn,hn'⟩ :=
      ((he0.eventually (gt_mem_nhds he)).and (hy.eventually (Metric.ball_mem_nhds Y he))).exists
    exact ⟨J n, b n, ht n, (hb n).trans (show e n < ε from hn).le, (Metric.mem_ball.mp hn').le⟩

end OAI.NumberTheory.BSD.C08.Greedy
