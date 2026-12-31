module

public import OAI.NumberTheory.Langlands.BlochKato.Crossover.Tickets
import OAI.NumberTheory.Langlands.Majorant
public import OAI.NumberTheory.Langlands.RankHomGrid
import OAI.NumberTheory.Langlands.Score.PairLayer

/-!
# A one-marginal first variation estimate

Grade the degree H through a finite cell chain C. Grading gives an upper
estimate: degree is bounded by the total of each cell HN score paired
with the respective graded image of a given cut.

Along a product direction we have an embedding of a second chain A,
reading each cell of C through one cell of A by a rank homomorphism.
Every cut of the second lattice can be tested in the first (T),
preserving its degree and in grading reading exactly the same way.

Suppose also (as arranged in §S8) that charges are balanced on these two
grids: aggregating degrees of cells over i yields degree of i. We deduce
a pairing bound using layer cake. We can test between any two consecutive
prefixes of A, in particular at HN cuts. This controls pairing between
HN scores on C and the corresponding ones of A via T. The sum of these
pairings dominates A's total energy.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Crossover

open MeasureTheory

variable {n p : ℕ} {L N : Type}
  [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice N] [Ranked N] [CutOK N]

variable {D : Degree L} {A : FlagChain L n} {H : Degree N} {C : FlagChain N p}
variable [Degree.GridAPI.{0}] [Degree.EnergyAPI.{0}]

private lemma capped (a : Cash H C) (x : N) (hx : H x ≠ ⊥) :
    (H x).toReal ≤ ∑ k, (slope H C k).pair (.ind (RankIcc.cut (C.le k) x)) := by
  have fin := (a.2 0).hn_l2
  have g := Degree.GridAPI.gf H fin C
  have pf := Degree.GridAPI.pf H fin
  have h := (pf.ind_mem x).mpr hx
  rw [← pf.ind_val]
  refine (g.grade_le a.2 h).trans (Finset.sum_le_sum fun k _ => ?_)
  have pf' := Degree.GridAPI.pf (H.slice' (C.le k)) (slope_l2 a k)
  have u := pf'.major (g.grade_mem a.2 h k)
  simpa [Score.slice_ind, Degree.hn2_eq (H.slice' (C.le k)) (slope_l2 a k), slope] using u

def arm (D : Degree L) (A : FlagChain L n) (u : Fin p → Fin n)
    (f : ∀ k, RankHom (A.Cell (u k)) (C.Cell k)) (k) : Score (C.Cell k) :=
  (f k).mapScore (slope D A (u k))

variable (a : Cash D A) (c : Cash H C)
  (u : Fin p → Fin n) (f : ∀ k, RankHom (A.Cell (u k)) (C.Cell k))
  (T : L → N) (cut : ∀ k x, RankIcc.cut (C.le k) (T x) =
    f k (RankIcc.cut (A.le (u k)) x))
  (dt : ∀ x, H (T x) = D x)
  (exact : ∀ s, quote H C (s ∘ u) = quote D A s)
include a c cut dt exact

private theorem across (z : ∀ i, A.Cell i) (hz : ∀ i, D (z i) ≠ ⊥) :
    ∑ i, ((D (z i)).toReal - (D (A.lo i)).toReal) ≤
      ∑ k, (slope H C k).pair (.ind (f k (z (u k)))) := by
  let w k := (slope H C k).pair (.ind (f k (z (u k))))
  have split (i) : (D (z i)).toReal - (D (A.lo i)).toReal ≤
      ∑ k, if u k = i then w k else 0 := by
    let price (j : Fin n) : ℝ := if j < i then 1 else 0
    have pre : quote H C (price ∘ u) = (D (A.lo i)).toReal := by
      rw [exact, FlagChain.lo, ← prefix_mean (fun j => (a.2 j).finite)]
      simp [quote, price, prefixSum, ite_mul]
    rw [sub_le_iff_le_add, ← pre, ← dt]
    refine (capped c _ (by rw [dt]; exact hz i)).trans_eq ?_
    rw [quote, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [cut, Function.comp_apply, price]
    rcases lt_trichotomy (u k) i with h|rfl|h
    · have le := (A.hi_le_lo h).trans (z i).lower
      have eq : RankIcc.cut (A.le (u k)) (z i) = ⊤ := by
        apply RankIcc.val_injective
        rw [RankIcc.val_cut, inf_eq_right.mpr le, sup_eq_left.mpr (A.le _), RankIcc.val_top]
      rw [eq, map_top, Score.pair_ind_top, ite_eq_right h.ne, ite_eq_left h, zero_add, one_mul]
    · simp [w]
    · have le := (z i).upper.trans (A.hi_le_lo h)
      have eq : RankIcc.cut (A.le (u k)) (z i) = ⊥ :=
        RankIcc.val_injective (sup_eq_right.mpr (inf_le_left.trans le))
      rw [eq, map_bot, Score.pair_ind_bot, ite_eq_right h.ne', ite_eq_right h.not_gt, zero_add, zero_mul]
  refine (Finset.sum_le_sum fun i _ => split i).trans_eq ?_
  rw [Finset.sum_comm]
  simp [w]

set_option backward.isDefEq.respectTransparency.types false in
theorem rail :
    ∑ i, (slope D A i).pair (slope D A i) ≤
      ∑ k, (slope H C k).pair (arm D A u f k) := by
  have layer (t : ℝ) :
      ∑ i, (slope D A i).pairLayer (slope D A i) t ≤
      ∑ k, (slope H C k).pairLayer (arm D A u f k) t := by
    let z i := (slope D A i).ge t
    have opt i : (D.slice' (A.le i)).IsOpt t (z i) := Degree.isHN _ t
    have use i : D (z i).val ≠ ⊥ := by
      have d := (opt i).ne_bot
      rw [Degree.slice'_eq _ (A.le i) (a.2 i.castSucc).finite (a.2 i.succ).finite,
        Degree.slice_ne_bot_iff] at d
      exact d
    have eq i : (D (z i).val).toReal - (D (A.lo i)).toReal =
        (slope D A i).pair (.ind (z i)) := by
      apply EReal.coe_injective
      rw [EReal.coe_sub, D.coe_of_ne_bot (use i), D.coe_of_ne_bot
        (show D (A.lo i) ≠ ⊥ from (a.2 i.castSucc).finite)]
      exact (Degree.slice'_apply _ (h:=A.le i)
        (a.2 i.castSucc).finite (a.2 i.succ).finite (z i)).symm.trans
        (opt i).tight.eq_pair_hn
    have ineq := across a c u f T cut dt exact z use
    simp only [eq] at ineq
    simp only [Score.pairLayer, arm, RankHom.ge_mapScore, Finset.sum_sub_distrib]
    refine sub_le_sub ineq ?_
    split_ifs
    · rw [mean_sum a, mean_sum c]
    · simp
  have sr (k) : (arm D A u f k).L2 := (slope_l2 a _).mapScore _
  have hl (i) := (slope_l2 a i).pair_by_layer (slope_l2 a i)
  have hr (k) := (slope_l2 c k).pair_by_layer (sr k)
  simp_rw [(hl _).2, (hr _).2]
  rw [← integral_finsetSum _ (fun i _ => (hl i).1),
    ← integral_finsetSum _ (fun k _ => (hr k).1)]
  exact integral_mono (integrable_finsetSum _ (fun i _ => (hl i).1))
    (integrable_finsetSum _ (fun k _ => (hr k).1)) layer

end OAI.NumberTheory.Langlands.BlochKato.Crossover
