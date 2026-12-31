module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability.Support
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Prism
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormComponentTopology
public import OAI.Probability.Langlands.Call
public import OAI.NumberTheory.Langlands.PrismSandwich
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LatRankCC
import OAI.NumberTheory.Langlands.Score.ScoreCall
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.Score.Bounds
import OAI.NumberTheory.Langlands.Score.ConstLaw
import OAI.NumberTheory.Langlands.PrismScore

/-! # Constructing a form from an integrable score via clipping -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability

open Probability.Langlands

open _root_.MeasureTheory Set
open scoped Ac

open Filter Topology
open scoped RankMetric

noncomputable section

private theorem limits {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    {G : Score L} (hg : G.L1) :
    Tendsto (fun n : ℕ ↦ (G ⊓ .constant n).mean) atTop (𝓝 G.mean) ∧
    Tendsto (fun n : ℕ ↦ (G ⊔ .constant (-n)).mean) atTop (𝓝 G.mean) := by
  constructor
  · have h := tendsto_const_nhds (x := G.mean) |>.sub (tendsto_callPayoff_atTop hg)
    rw [sub_zero] at h
    exact (h.comp tendsto_natCast_atTop_atTop).congr fun n ↦
      sub_eq_iff_eq_add'.mpr (Score.callPayoff_add_inf hg n).symm
  · have h := tendsto_callPayoff_add_atBot hg
    simp_rw [G.law_real_univ, Score.callPayoff_eq hg, sub_add_cancel] at h
    exact h.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)

variable {R : Arith} [Coherent R] [Complete R] {Q : R.Bundle}
  {v : R.Place} (s : Specialization v) [s.Good]

private theorem mean_chart (hw : v.weight = 1) {H : Score Q.Cut}
    {z : v.Lat Q} (hz : (s.prism Q).Sends H z) :
    rk (inChart z) - Q.deg = H.mean := by
  have e := hz.rk_sub
  rw [Place.Lat.rank_zero, sub_zero, Place.Lat.rank_eq, hw, div_one] at e
  exact e

/-- Modify by the clips and pass to the form limit. -/
theorem clip_limit [FormComplete R] (hw : v.weight = 1) {G : Score Q.Cut} (hg : G.L1) :
    ∃ (x : Q.Chart) (z : ℕ → v.Lat Q),
      Supported v x ∧ x.deg - Q.deg = G.mean ∧
      Q.deg - (Q.form.base ⊓ x).deg ≤ -(G ⊓ .constant 0).mean ∧
      (∀ n, (s.prism Q).Sends (G ⊓ .constant ↑(n : ℕ) ⊔ .constant (-n)) (z n)) ∧
      Tendsto (fun n ↦ inChart (z n)) atTop (𝓝 x) := by
  have hc (t) : (Score.constant t : Score Q.Cut).L1 :=
    (Score.bounded_constant _).l2.l1
  obtain ⟨low,high⟩ := limits hg
  let H (m n : ℕ) := G ⊓ .constant n ⊔ .constant (-m)
  let f m n := inChart ((s.prism Q).send (H m n))
  have hi (m n) : (H m n).L1 := (hg.inf (hc _)).sup (hc _)
  have hs (m n) := (s.prism Q).sends_bounded (F := H m n)
    ⟨-m,n,le_sup_right, sup_le inf_le_right
      (Score.constant_mono ((neg_nonpos.mpr (by positivity)).trans (by positivity)))⟩
  have r (m n) : rk (f m n) - Q.deg = (H m n).mean := mean_chart s hw (hs m n)
  have lo {k m n} (h : k ≤ n) : (G ⊓ .constant (k : ℕ)).mean ≤ rk (f m n) - Q.deg := by
    rw [r]
    exact Score.mean_monotone (hg.inf (hc _)) (hi ..)
      ((inf_le_inf le_rfl (Score.constant_mono (by exact_mod_cast h))).trans le_sup_left)
  have up {k m n : ℕ} (h : k ≤ m) : rk (f m n) - Q.deg ≤ (G ⊔ .constant (-k)).mean := by
    rw [r]
    exact Score.mean_monotone (hi ..) (hg.sup (hc _))
      (sup_le_sup inf_le_left (Score.constant_mono (neg_le_neg (by exact_mod_cast h))))
  have mono {m m' n n' : ℕ} (hm : m' ≤ m) (hn : n ≤ n') : f m n ≤ f m' n' :=
    (hs m n).mono (hs m' n') (sup_le_sup
      (inf_le_inf le_rfl (Score.constant_mono (by exact_mod_cast hn)))
      (Score.constant_mono (neg_le_neg (by exact_mod_cast hm))))
  have c : CauchySeq (fun n ↦ f n n) := by
    rw [Metric.cauchySeq_iff]
    intro ε he
    obtain ⟨k,h⟩ := ((high.sub low).eventually
      (gt_mem_nhds (by simpa using he))).exists
    refine ⟨k, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_rdist, rdist_eq]
    have l : f (max m n) k ≤ f m m ⊓ f n n :=
      le_inf (mono (le_max_left ..) hm) (mono (le_max_right ..) hn)
    have u : f m m ⊔ f n n ≤ f k (max m n) :=
      sup_le (mono hm (le_max_left ..)) (mono hn (le_max_right ..))
    exact lt_of_le_of_lt (by
      rw [← sub_sub_sub_cancel_right _ _ Q.deg]
      exact sub_le_sub
        ((sub_le_sub (rk_mono u) le_rfl).trans (up le_rfl))
        ((lo le_rfl).trans (by gcongr; exact rk_mono l))) h
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete c
  refine ⟨x,_,?_,?_,?_,fun n ↦ hs n n,hx⟩
  · exact mem_closure_of_tendsto hx (.of_forall fun n ↦ mem_range_self _)
  · exact tendsto_nhds_unique
      (((continuous_rk.tendsto _).comp hx).sub_const Q.deg)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le low high (fun _ ↦ lo le_rfl) (fun _ ↦ up le_rfl))
  · rw [inf_comm,
      ← neg_le_neg_iff, neg_neg, neg_sub]
    change _ ≤ rk (x ⊓ Q.form.base) - Q.deg
    apply ge_of_tendsto' (((continuous_rk.tendsto _).comp (hx.inf_nhds tendsto_const_nhds)).sub_const _)
    intro n
    have i := mean_chart s hw ((hs n n).inf_constant 0)
    rw [shift_zero, inChart_inf, inChart_zero] at i
    change _ ≤ rk (f n n ⊓ Q.form.base) - Q.deg
    refine le_trans ?_ i.ge
    exact Score.mean_monotone (hg.inf (hc _)) ((hi ..).inf (hc _))
      (le_inf ((inf_le_inf le_rfl (Score.constant_mono (by positivity))).trans le_sup_left)
        inf_le_right)

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability
