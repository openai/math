module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.Matches.Metric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Signed
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.Ruler
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalPlace

/-!
# Depth under reversal
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.Matches

open Place

variable [TangentAPI] {R S : Arith} [R.IsDense] {r : Reversal R S}
  {v : R.Place} {w : S.Place} {h : r.Reflects v w} {e : v.Eval} {f : w.Eval}
  (m : h.Matches e f) (s : Specialization v) (t : Specialization w) [s.Good] [t.Good]
  (A B : R.Bundle) (g : Mor A.gen B.gen)
include m

theorem signed_winDist (d : ℝ) (p q : (A.bip B).Cut) :
    f.winDist t ((r.bundle B).bip (r.bundle A)) d
      ((r.signed A B).push (r.cut p)) ((r.signed A B).push (r.cut q)) =
    e.winDist s (A.bip B) d p q := by
  rw [← map_signedIso, Eval.winDist_reindexed, m.winDist_cut s t]

include s t

theorem reversal_strict :
    f.Strict (r.bundle B) (r.bundle A) (r.g.map g) ↔ e.Strict A B g := by
  rw [e.strict_iff_axis s, f.strict_iff_axis t, rat_graph,
    ← r.signed_graph A B g, ← r.signed_inr A B, rank_bundle, rank_bundle, add_comm B.rank]
  simp only [m.signed_winDist s t]

variable [R.Spot] [S.Spot]

theorem reversal_q (hg : A.Rat B g) (a : ℝ) :
    f.q (r.bundle B) (r.bundle A) (r.g.map g) a = e.q A B g a := by
  have aux : closure (Set.Ioi 0) ⊆
      {a | f.q (r.bundle B) (r.bundle A) (r.g.map g) a = e.q A B g a} := by
    refine closure_minimal ?_ (isClosed_eq (f.spot.q_continuous ..) (e.spot.q_continuous ..))
    intro d hd
    have := m.signed_winDist s t A B d g.graph bip.inl.range
    rw [signed_graph, signed_inl, e.winDist_to_source s hg hd,
      f.winDist_to_source t ((r.rat_graph ..).mpr hg) hd] at this
    exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) this
  rw [closure_Ioi] at aux
  rcases le_total 0 a with h | h
  · exact aux h
  · simpa [Eval.q, Eval.reducedRank, not_lt.mpr h] using aux (a := 0) Set.self_mem_Ici

private theorem threshold (a : ℝ) :
    (-↑a ≤ f.depth (r.bundle B) (r.bundle A) (r.g.map g) ↔ -↑a ≤ e.depth A B g) ∧
    (-↑a ≤ e.depth A B g → ∀ d,
      f.qShift (r.bundle B) (r.bundle A) (r.g.map g) a d = e.qShift A B g a d) := by
  have hi := h.fits_shift B (add_neg_cancel a)
  have x := f.read_from_source (r.bundle B) _ (r.bundle A) a _
    (f.spot.strict_integral hi.hom) (f.spot.strict_integral hi.inv) (r.g.map g)
  erw [IsoA.refl_hom, Mor.aid_seq, m.reversal_strict s t A (B.shift v a) g] at x
  rw [← e.strict_shift_target]
  exact ⟨x.1.symm, fun k d => (x.2 k d).symm.trans
    (m.reversal_q s t A (B.shift v a) g k.rat d)⟩

theorem reversal_depth :
    f.depth (r.bundle B) (r.bundle A) (r.g.map g) = e.depth A B g := by
  have ht (c : ℝ) := (m.threshold s t A B g (-c)).1
  simp only [EReal.coe_neg, neg_neg] at ht
  apply le_antisymm <;> by_contra! hl <;> obtain ⟨c,x,y⟩ := EReal.exists_between_coe_real hl
  · exact x.not_ge ((ht c).mp y.le)
  · exact x.not_ge ((ht c).mpr y.le)

theorem reversal_qShift (a : ℝ) (ha : -↑a ≤ e.depth A B g) (d : ℝ) :
    f.qShift (r.bundle B) (r.bundle A) (r.g.map g) a d = e.qShift A B g a d :=
  (m.threshold s t A B g a).2 ha d

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.Matches
