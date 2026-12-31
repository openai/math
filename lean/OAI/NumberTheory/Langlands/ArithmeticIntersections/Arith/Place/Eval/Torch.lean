module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.Ruler
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Domain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage

/-!
# Getting depth bounds back from tensor products
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

open scoped Ac

variable {R : Arith} [R.Spot] [TangentAPI] {v : R.Place} (e : v.Eval)
variable (s : Specialization v) [s.Good]
variable {A B C D : R.Bundle} {f : Mor A.gen B.gen} {g : Mor C.gen D.gen}

include s

theorem strict_of_q_zero (hf : A.Rat B f) {a : ℝ} (ha : 0 < a) (h : e.q A B f a = 0) :
    e.Strict A B f := by
  refine (e.strict_iff_axis s).mpr ⟨hf, fun t ht => le_antisymm ?_ ?_⟩
  · rw [winDist_to_target _ _ hf ht]
    exact sub_le_self _ (mul_nonneg (by norm_num) (div_nonneg (trace_nonneg ..) ht.le))
  · have hp := lt_min ha ht
    have z : e.Strict A B 0 := by rw [e.spot.strict_iff, e.spot.depth_zero]; exact le_top
    have src : (0 : Mor A.gen B.gen).graph = bip.inl.range := by
      rw [(bip.short_inl _ _).exact.range]; ext x; simp [Mor.mem_graph, eq_comm]
    rw [← ((e.strict_iff_axis s).mp z).2 _ hp, src]
    refine (e.winDist_triangle s _ _ _ f.graph _).trans ?_
    rw [winDist_comm, winDist_to_source _ _ hf hp]
    have q := (e.spot.q_mono A B f (min_le_left a t)).trans_eq h
    exact (add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos (by norm_num) q)).trans
      (e.winDist_mono s _ _ _ (min_le_right ..))
private theorem strict_of_tensor (hf : A.Rat B f)
    (hg : e.depth C D g ≠ ⊥)
    (h : e.depth C D g < e.depth (A.tensor C) (B.tensor D) (f ⊗ₐ g)) :
    e.Strict A B f := by
  let X := Bundle.of (A.graph B f).obj
  let u := X.map A (A.src B f)
  let w := X.map B (A.tgt B f)
  have eu : u ≫ₐ f = w := by
    change (X.iso.inv ≫ₐ A.mapIn _) ≫ₐ f = X.iso.inv ≫ₐ B.mapIn _
    rw [Mor.seq_assoc]
    exact congrArg _ (show A.mapIn _ ≫ₐ f = _ from hf.roof)
  have hu : 0 ≤ e.depth X A u :=
    e.spot.strict_iff.mp (e.spot.strict_integral (X.integral_map A _))
  have sw : e.Strict X B w := e.spot.strict_integral (X.integral_map B _)
  have ok (d : EReal) (hd : 0 ≤ d) := (EReal.bot_lt_zero.trans_le hd).ne'
  have pos : 0 < e.depth X B w := by
    by_contra! l
    have z : 0 ≤ e.depth (X.tensor C) (A.tensor C) (u ▷ₐ C.gen) := by
      have a := e.depth_aid_nonneg C
      rw [e.spot.depth_tensor (ok _ hu) (ok _ a)]
      exact add_nonneg hu a
    have lb := h.trans_le ((le_add_of_nonneg_left z).trans (e.spot.depth_seq ..))
    rw [← tMap_seq, eu, Mor.aid_seq, e.spot.depth_tensor
      (ok _ (e.spot.strict_iff.mp sw)) hg] at lb
    exact lb.not_ge (add_le_of_nonpos_left l)
  obtain ⟨t,a,b⟩ := EReal.exists_between_coe_real pos
  have h := (e.spot.q_eq_zero sw (EReal.coe_pos.mp a)).mpr b.le
  refine strict_of_q_zero e s hf (EReal.coe_pos.mp a) ?_
  simpa only [w, e.spot.q_map, Bundle.range_tgt] using! h

/-- Before bounding the depth of f, we can do so after tensoring by g
of known finite depth. -/
theorem bounded_of_tensor (hf : A.Rat B f)
    (hg : 0 ≤ e.depth C D g) (fin : e.depth C D g < ⊤)
    (h : 0 ≤ e.depth (A.tensor C) (B.tensor D) (f ⊗ₐ g)) :
    e.depth A B f ≠ ⊥ := by
  obtain ⟨t,gt,-⟩ := EReal.exists_between_coe_real fin
  let Y := B.shift v t
  let i : Mor B.gen Y.gen := aid _
  have bt : (t : EReal) ≤ e.depth B Y i := by
    rw [e.spot.depth_shift_target]
    exact le_add_of_nonneg_left (e.depth_aid_nonneg B)
  have ok := ((EReal.bot_lt_coe t).trans_le bt).ne'
  suffices e.Strict A Y (f ≫ₐ i) by
    have z := (e.strict_shift_target _).mp this
    simp only [i, Mor.seq_aid, ← EReal.coe_neg] at z
    exact ((EReal.bot_lt_coe _).trans_le z).ne'
  refine strict_of_tensor e s (hf.seq (e.spot.depth_rat ok))
    ((EReal.bot_lt_zero.trans_le hg).ne') ?_
  have a := e.depth_aid_nonneg D
  have z : (t : EReal) ≤ e.depth (B.tensor D) (Y.tensor D) (i ▷ₐ D.gen) := by
    rw [e.spot.depth_tensor ok (EReal.bot_lt_zero.trans_le a).ne']
    exact bt.trans (le_add_of_nonneg_right a)
  have r := gt.trans_le (z.trans ((le_add_of_nonneg_left h).trans (e.spot.depth_seq ..)))
  rwa [← tMap_seq, Mor.seq_aid g] at r

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval
