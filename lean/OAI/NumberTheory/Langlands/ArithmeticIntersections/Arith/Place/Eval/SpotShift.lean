module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpotAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map

/-! # Window ranks for target-shifted arrows -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

open scoped Ac

variable {R : Arith} {v : Place R}
variable {A B C : R.Bundle} {f : Mor A.gen B.gen}
variable (e : v.Eval)

/-- Rank after a target shift (by an upper bound on poles). -/
@[expose] def qShift (A B : R.Bundle) (f : Mor A.gen B.gen) (a s : ℝ) : ℝ :=
  e.q A (B.shift v a) f s

variable [R.Spot]

theorem strict_aid (A) : e.Strict A A (aid _) :=
  e.spot.strict_integral A.integral_aid

theorem depth_aid_nonneg (A) : 0 ≤ e.depth A A (aid _) :=
  e.spot.strict_iff.mp (e.strict_aid _)

variable {e} in
theorem Strict.seq {g : Mor B.gen C.gen} (h : e.Strict A B f) (k : e.Strict B C g) :
    e.Strict A C (f ≫ₐ g) :=
  e.spot.strict_iff.mpr ((add_nonneg (e.spot.strict_iff.mp h)
    (e.spot.strict_iff.mp k)).trans (e.spot.depth_seq ..))

theorem q_post_iso {g : Mor B.gen C.gen} {j : Mor C.gen B.gen}
    (hf : e.Strict A B f) (hg : e.Strict B C g) (hj : e.Strict C B j)
    (h : g ≫ₐ j = aid _) :
    e.q A C (f ≫ₐ g) = e.q A B f := by
  funext s
  refine le_antisymm (le_min_iff.mp (e.spot.q_seq hf hg s)).1 ?_
  simpa [h] using (le_min_iff.mp (e.spot.q_seq (hf.seq hg) hj s)).1

theorem strict_shift_target (a : ℝ) :
    e.Strict A (B.shift v a) f ↔ -↑a ≤ e.depth A B f := by
  rw [← EReal.coe_neg, e.spot.le_depth]
  change _ ↔ (fun t => e.Strict A (B.shift v t) f) (- -a)
  rw [neg_neg]

theorem qShift_zero (hf : 0 ≤ e.depth A B f) (s) :
    e.qShift A B f 0 s = e.q A B f s := by
  have h : e.Strict B (B.shift v 0) (aid _) :=
    (e.strict_shift_target _).mpr (by simpa using e.depth_aid_nonneg B)
  have k : e.Strict (B.shift v 0) B (aid B.gen) := by
    rw [e.spot.strict_iff,e.spot.depth_shift_source]
    simpa using e.depth_aid_nonneg B
  simpa [qShift] using congrFun (e.q_post_iso (e.spot.strict_iff.mpr hf) h k (by simp)) s

theorem qShift_nonneg (A B f a s) : 0 ≤ e.qShift A B f a s := e.spot.q_nonneg ..

theorem qShift_mono (A B f a) : Monotone (e.qShift A B f a) := e.spot.q_mono ..

theorem qShift_le {a : ℝ} (hf : -↑a ≤ e.depth A B f) (s) :
    e.qShift A B f a s ≤ (Langlands.len R.G).rk f :=
  e.spot.q_le ((e.strict_shift_target _).mpr hf) _

theorem qShift_add {a : ℝ} {g} (hf : -↑a ≤ e.depth A B f) (hg : -↑a ≤ e.depth A B g) (s) :
    e.qShift A B (f + g) a s ≤ e.qShift A B f a s + e.qShift A B g a s :=
  e.spot.q_add ((e.strict_shift_target _).mpr hf) ((e.strict_shift_target _).mpr hg) _

theorem qShift_neg {a : ℝ} (hf : -↑a ≤ e.depth A B f) (s) :
    e.qShift A B (-f) a s = e.qShift A B f a s := by
  have h (X) : e.Strict X X (-aid _) := by
    rw [e.spot.strict_iff, e.spot.depth_neg]
    exact e.depth_aid_nonneg X
  simpa [qShift] using congrFun (e.q_post_iso ((e.strict_shift_target _).mpr hf)
    (h _) (h _) (by simp)) s

theorem qShift_anti {a b : ℝ} (hf : -↑a ≤ e.depth A B f) (ha : a ≤ b) (s) :
    e.qShift A B f b s ≤ e.qShift A B f a s := by
  have h : e.Strict (B.shift v a) (B.shift v b) (aid B.gen) := by
    rw [e.strict_shift_target,e.spot.depth_shift_source]
    exact (EReal.neg_le_neg_iff.mpr (EReal.coe_le_coe ha)).trans
      (le_add_of_nonneg_left (e.depth_aid_nonneg B))
  have k := (le_min_iff.mp (e.spot.q_seq ((e.strict_shift_target _).mpr hf) h s)).1
  erw [Mor.seq_aid] at k
  exact k

private theorem q_double_shift {a b : ℝ} (hf : e.Strict A ((B.shift v a).shift v b) f) :
    e.q A (B.shift v (a+b)) f = e.q A ((B.shift v a).shift v b) f := by
  have h : e.Strict ((B.shift v a).shift v b) (B.shift v (a+b)) (aid B.gen) := by
    rw [e.strict_shift_target,e.spot.depth_shift_source,e.spot.depth_shift_source,add_assoc,
      ← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_add, ← neg_add]
    exact le_add_of_nonneg_left (e.depth_aid_nonneg B)
  have k : e.Strict (B.shift v (a+b)) ((B.shift v a).shift v b) (aid B.gen) := by
    rw [e.spot.strict_iff,e.spot.depth_shift_source,e.spot.depth_shift_target,
      e.spot.depth_shift_target,add_assoc _ (a:EReal) (b:EReal),← EReal.coe_add,
      add_assoc, ← EReal.coe_neg, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero]
    exact e.depth_aid_nonneg B
  have t := e.q_post_iso hf h k (Mor.seq_aid _)
  erw [Mor.seq_aid] at t
  exact t

theorem qShift_delay {a b s : ℝ} (hf : -↑a ≤ e.depth A B f) (hs : 0 ≤ s) (hb : 0 ≤ b) :
    e.qShift A B f (a+b) (s+b) * (s+b) = e.qShift A B f a s * s := by
  have h := (e.strict_shift_target _).mpr hf
  have h' : e.Strict A ((B.shift v a).shift v b) f :=
    (e.strict_shift_target _).mpr
      (le_trans (by rw [← EReal.coe_neg]; exact EReal.coe_nonpos.mpr (neg_nonpos.mpr hb)) (e.spot.strict_iff.mp h))
  unfold qShift
  rw [e.q_double_shift h']
  exact e.spot.q_shift_target h hs hb

variable {e} in
theorem Strict.shift (h : e.Strict A B f) (a : ℝ) :
    e.Strict (A.shift v a) (B.shift v a) f := by
  rw [e.strict_shift_target, e.spot.depth_shift_source]
  exact le_add_of_nonneg_left (e.spot.strict_iff.mp h)

theorem qShift_seq {a b : ℝ} {g : Mor B.gen C.gen}
    (hf : -↑a ≤ e.depth A B f) (hg : -↑b ≤ e.depth B C g) (s) :
    e.qShift A C (f ≫ₐ g) (a+b) s ≤ min (e.qShift A B f a s) (e.qShift B C g b s) := by
  have h := (e.strict_shift_target _).mpr hf
  have k := (e.strict_shift_target _).mpr hg
  unfold qShift
  rw [add_comm,e.q_double_shift (h.seq (k.shift a)), ← e.spot.q_shift k a]
  exact e.spot.q_seq h (k.shift a) _

theorem depth_wr_ge {t : ℝ} (h : t ≤ e.depth A B f) (hc : 0 < C.rank) :
    t ≤ e.depth (A.tensor C) (B.tensor C) (f ▷ₐ C.gen) := by
  rw [e.spot.depth_wr (e.spot.depth_rat ((EReal.bot_lt_coe _).trans_le h).ne') hc]
  exact h

theorem qShift_wr {a : ℝ} (hf : -↑a ≤ e.depth A B f) (hc : 0 < C.rank) (s) :
    e.qShift (A.tensor C) (B.tensor C) (f ▷ₐ C.gen) a s = e.qShift A B f a s * C.rank := by
  have h := (e.strict_shift_target _).mpr hf
  have w : e.Strict (A.tensor C) ((B.shift v a).tensor C) (f ▷ₐ C.gen) := by
    rw [e.spot.strict_iff,e.spot.depth_wr h.rat hc]
    exact e.spot.strict_iff.mp h
  have u : e.Strict ((B.shift v a).tensor C) ((B.tensor C).shift v a) (aid _) := by
    have v' : ((-a : ℝ) : EReal) ≤ e.depth (B.shift v a) B (aid B.gen) := by
      rw [e.spot.depth_shift_source, EReal.coe_neg]
      exact le_add_of_nonneg_left (e.depth_aid_nonneg B)
    have i := e.depth_wr_ge v' hc
    rw [e.strict_shift_target]
    erw [tMap_aid,EReal.coe_neg] at i
    exact i
  have z : e.Strict ((B.tensor C).shift v a) ((B.shift v a).tensor C) (aid _) := by
    have v' : a ≤ e.depth B (B.shift v a) (aid B.gen) := by
      rw [e.spot.depth_shift_target]
      exact le_add_of_nonneg_left (e.depth_aid_nonneg B)
    have i := e.depth_wr_ge v' hc
    erw [tMap_aid] at i
    rw [e.spot.strict_iff,e.spot.depth_shift_source]
    refine le_trans ?_ (add_le_add_left i (-↑a))
    rw [← EReal.coe_neg, ← EReal.coe_add, add_neg_cancel,EReal.coe_zero]
  have i := e.q_post_iso w u z (Mor.seq_aid _)
  erw [Mor.seq_aid] at i
  exact (congrFun i s).trans (e.spot.q_wr h C s)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval
