module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TangentAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.SpotShift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowRat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank
import OAI.NumberTheory.Langlands.MorMetric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage

/-!
# Reading graphs along the axes

For a rational arrow, distances of the graph to the two axes independently read off:

* its normalized window image rank,
* its strictness (projection onto source modulo evaluated length zero).

Unlike formulas comparing two graphs by subtraction this works *before* strictness.
Under reversal the two readings will stay invariant.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

open scoped Ac

variable {R : Arith} {v : R.Place} (e : v.Eval) (s : Specialization v) [s.Good]

private theorem winGap_proj (A B C : R.Bundle)
    {i : Mor B.obj A.obj} {q : Mor A.obj C.obj} (h : ShortExactA i q)
    {p : A.Cut} (hp : A.Rational p) (t : ℝ) :
    e.winGap s A t p (B.map A i).range =
      (e.trace C.obj t - e.trace (q.push (A.sat p)).quot t) / t := by
  have r := v.reduce_rightExact (-t) 0
  have axis : s.sp (-t) 0 A (B.map A i).range = ((v.reduce (-t) 0).map q).pull ⊥ := by
    apply le_antisymm
    · rw [← Mor.push_le_iff, ← s.sp_bot (-t) 0 C]
      apply s.push_sp_le
      rw [← Mor.range_seq, Bundle.map_seq_map, h.exact.seq_eq_zero, Bundle.map_zero,
        Mor.range_zero]
    · rw [Mor.pull_bot, ← (r h.exact h.epic).1.range, ← Mor.push_top, ← s.sp_top (-t) 0 B]
      exact s.push_sp_le _ _ B A i (Mor.push_top _).le
  have l := v.isLocal_reduce (-t) 0 C.obj
  rw [winGap, axis, ← gap_gc e (v.isLocal_reduce ..) l,
    s.sp_eq_spRat _ _ hp, Place.spRat, ← r.sub_push, gap, inf_bot_eq,
    ← e.subrank_apply l ⊥, subrank_bot, sub_zero, r.sub_eq_ker_proj]
  congr 1
  exact (eq_sub_iff_add_eq).mpr (e.len_exact l
    ⟨Sb.incl_monic _, Mor.exact_ker _, r.map_epic (Sb.proj_epic _)⟩).symm

theorem winDist_reindexed (A B : R.Bundle) (i : IsoA A.obj B.obj) (t : ℝ) (p q : A.Cut) :
    e.winDist s B t ((A.map B i.hom).push p) ((A.map B i.hom).push q) =
      e.winDist s A t p q := by
  let k := (v.reduce (-t) 0).iso i
  have sp (x : A.Cut) :
      k.hom.push (s.sp (-t) 0 A x) = s.sp (-t) 0 B ((A.map B i.hom).push x) := by
    refine le_antisymm (s.push_sp_le _ _ A B i.hom le_rfl) ?_
    apply k.inv_monic.push_le_push.mp
    rw [← Mor.seq_push, IsoA.hom_inv, Mor.aid_push]
    apply s.push_sp_le
    rw [← Mor.seq_push, Bundle.map_seq_map, IsoA.hom_inv, Bundle.map_aid, Mor.aid_push]
  have g (x y : A.Cut) :
      e.winGap s B t ((A.map B i.hom).push x) ((A.map B i.hom).push y) =
        e.winGap s A t x y := by
    rw [winGap, winGap, ← sp, ← sp,
      gap_gc e (v.isLocal_reduce ..) (v.isLocal_reduce ..), k.hom_monic.pull_push]
  rw [winDist, winDist, g, g]

variable [TangentAPI]

private theorem winDist_eq_gap (A : R.Bundle) {t : ℝ} (ht : 0 < t) (p q : A.Cut) :
    e.winDist s A t p q = 2 * e.winGap s A t p q + rk q - rk p := by
  have g (x : A.Cut) := (TangentAPI.winGapLaws e s A).of_ge t ht (bot_le (a := x))
  unfold winGap gap at g
  simp only [Specialization.sp_bot, inf_bot_eq] at g
  unfold winDist winGap gap
  rw [inf_comm _ (s.sp (-t) 0 A q)]
  linear_combination (g q) - (g p)

variable {A B : R.Bundle} {f : Mor A.gen B.gen} {t : ℝ}

theorem winDist_to_target (hf : A.Rat B f) (ht : 0 < t) :
    e.winDist s (A.bip B) t f.graph bip.inr.range =
      A.rank + B.rank - 2 * (e.trace (A.domain B f).quot t / t) := by
  have g := winGap_proj e s (A.bip B) B A (bip.short_inr ..) hf t
  rw [Bundle.map_inr] at g
  have ea : e.trace A.obj t = t * A.rank := by
    rw [trace, e.len_reduce, width, zero_sub, neg_neg, max_eq_left ht.le, A.rank_eq_rk]
  have b : rk (@bip.inr _ A.gen B.gen).range = B.rank :=
    (Langlands.len R.G).rk_monic (bip.short_inr ..).monic
  rw [winDist_eq_gap e s _ ht, g, ea, b, Mor.rk_graph, sub_div,
    mul_div_cancel_left₀ _ ht.ne']
  change 2 * (A.rank - e.trace (A.domain B f).quot t / t) + B.rank - A.rank = _
  ring

theorem winDist_to_source (hf : A.Rat B f) (ht : 0 < t) :
    e.winDist s (A.bip B) t f.graph bip.inl.range = 2 * e.q A B f t := by
  have g := winGap_proj e s (A.bip B) A B (bip.short_inl ..) hf t
  rw [Bundle.map_inl] at g
  have a : rk (@bip.inl _ A.gen B.gen).range = Langlands.len R.G A.gen :=
    (Langlands.len R.G).rk_monic (bip.short_inl ..).monic
  rw [winDist_eq_gap e s _ ht, g, a, Mor.rk_graph, add_sub_cancel_right,
    q, reducedRank, ite_eq_left ht]
  rfl

omit [TangentAPI] in
private theorem loss_pos_criterion (X : R.C) :
    e.loss X = 0 ↔ ∀ t > (0 : ℝ), e.trace X t = 0 := by
  constructor
  · intro h t _
    have := (e.trace_le_loss X t).trans_eq h
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp (bot_unique this)) (e.trace_nonneg ..)
  · intro h
    apply bot_unique
    refine iSup_le fun t => ?_
    have : e.trace X t = 0 := by
      rcases lt_or_ge 0 t with ht | ht
      · exact h t ht
      · rw [trace, ← e.eLength_toReal, Length.isZero _ (v.reduce_isZero (neg_nonneg.mpr ht) X),
          ENNReal.toReal_zero]
    rw [this, ENNReal.ofReal_zero]; exact le_rfl

theorem strict_iff_axis :
    e.Strict A B f ↔ A.Rat B f ∧ ∀ t > (0 : ℝ),
      e.winDist s (A.bip B) t f.graph bip.inr.range = A.rank + B.rank := by
  rw [show e.Strict A B f ↔ A.Rat B f ∧ e.loss (A.domain B f).quot = 0 from
    ⟨fun h => ⟨h.rat, h.loss⟩, fun h => ⟨h.1, h.2⟩⟩, e.loss_pos_criterion]
  exact and_congr_right fun h => forall_congr' fun t => forall_congr' fun ht => by
    rw [winDist_to_target e s h ht, sub_eq_self]
    simp [ht.ne']

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

open scoped Ac

variable {R : Arith} [R.Spot] {v : R.Place} (e : v.Eval) (A D B : R.Bundle)
  (a : ℝ) (i : IsoA A.gen D.gen)
  (h : e.Strict (A.shift v (-a)) D i.hom)
  (k : e.Strict D (A.shift v (-a)) i.inv)
  (f : Mor D.gen B.gen)
include h k

/-- Reading a target shift as a source shift. -/
theorem read_from_source :
    (e.Strict D B f ↔ -↑a ≤ e.depth A B (i.hom ≫ₐ f)) ∧
      (e.Strict D B f → ∀ t, e.q D B f t = e.qShift A B (i.hom ≫ₐ f) a t) := by
  have back : i.inv ≫ₐ i.hom ≫ₐ f = f := by simp
  have source {B : R.Bundle} {g : Mor A.gen B.gen} :
      e.Strict (A.shift v (-a)) B g ↔ -↑a ≤ e.depth A B g := by
    rw [e.spot.strict_iff, e.spot.depth_shift_source, EReal.coe_neg, neg_neg,
      ← e.spot.depth_shift_target, ← e.spot.strict_iff, e.strict_shift_target]

  have hstrict (hf : e.Strict D B f) := source.mp (h.seq hf)
  refine ⟨⟨hstrict, fun g => back ▸ k.seq (source.mpr g)⟩, fun hf t => ?_⟩
  rw [← e.qShift_zero (e.spot.strict_iff.mp hf)]
  apply le_antisymm
  · have l := (le_min_iff.mp (e.qShift_seq ((e.strict_shift_target _).mp k) (hstrict hf) t)).2
    rwa [back, neg_add_cancel] at l
  · have z : -(0:ℝ) ≤ e.depth D B f := by simpa using e.spot.strict_iff.mp hf
    have l := (le_min_iff.mp (e.qShift_seq (source.mp h) z t)).2
    rwa [add_zero] at l

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval
