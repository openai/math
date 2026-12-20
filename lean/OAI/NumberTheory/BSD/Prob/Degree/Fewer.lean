module

public import OAI.NumberTheory.BSD.Prob.Degree.Basic
import OAI.NumberTheory.BSD.Prob.Degree.Deriv
import OAI.NumberTheory.BSD.Prob.Degree.Limits
import Mathlib.Analysis.Calculus.MeanValue

public section
open OAI.NumberTheory.HeckeWeil.AR Set Filter

namespace OAI.NumberTheory.BSD.Degree

variable {L M N : Type*} [RankLat L] [RankLat M] [RankLat N]

/-- Strict prefix lengths at all strikes increase between two intervals. -/
structure Fewer (D : Degree L) (x y : L) (E : Degree M) (a b : M) : Prop where
  closed_left : D.Closed
  reg_left : D.reg x
  le_left : x ≤ y
  closed_right : E.Closed
  reg_right : E.reg a
  le_right : a ≤ b
  count_le (t : ℝ) :
    len (D.strictBetween x y t) - len x ≤ len (E.strictBetween a b t) - len a

namespace Fewer

variable {D : Degree L} {E : Degree M} {G : Degree N} {x y : L} {a b : M} {u v : N}

lemma refl (h : D.Closed) (hx : D.reg x) (hxy : x ≤ y) :
    D.Fewer x y D x y :=
  ⟨h, hx, hxy, h, hx, hxy, fun _ => le_rfl⟩

variable (h : D.Fewer x y E a b)
include h

lemma trans (k : E.Fewer a b G u v) : D.Fewer x y G u v :=
  ⟨h.closed_left, h.reg_left, h.le_left, k.closed_right, k.reg_right, k.le_right,
    fun t => (h.count_le t).trans (k.count_le t)⟩

lemma antitone_call_sub :
    Antitone (fun t => E.callBetween a b t - D.callBetween x y t) := by
  intro s t hst
  exact image_le_of_deriv_right_le_deriv_boundary
    (B := fun _ => E.callBetween a b s - D.callBetween x y s)
    ((E.continuous_callBetween h.reg_right h.le_right).sub
      (D.continuous_callBetween h.reg_left h.le_left)).continuousOn
    (fun r _ => ((h.closed_right.hasDerivWithinAt_callBetween_right h.reg_right h.le_right r).sub
      (h.closed_left.hasDerivWithinAt_callBetween_right h.reg_left h.le_left r)).Ici_of_Ioi)
    le_rfl continuousOn_const (fun r _ => hasDerivWithinAt_const r _ _)
    (fun r _ => sub_nonpos.mpr (neg_le_neg (h.count_le r)))
    (right_mem_Icc.mpr hst)

lemma call_le (t : ℝ) : D.callBetween x y t ≤ E.callBetween a b t := by
  rw [← sub_nonneg, ← sub_zero (0 : ℝ)]
  refine le_of_tendsto ((h.closed_right.tendsto_callBetween h.reg_right h.le_right).sub
    (h.closed_left.tendsto_callBetween h.reg_left h.le_left)) ?_
  filter_upwards [eventually_ge_atTop t] with s hs using h.antitone_call_sub hs

lemma weak_le (t : ℝ) :
    len (D.weakBetween x y t) - len x ≤ len (E.weakBetween a b t) - len a :=
  le_of_tendsto_of_tendsto
    ((h.closed_left.tendsto_strictBetween_left h.reg_left h.le_left t).len.sub_const _)
    ((h.closed_right.tendsto_strictBetween_left h.reg_right h.le_right t).len.sub_const _)
    (.of_forall h.count_le)

lemma len_le (hy : D.reg y) : len y - len x ≤ len b - len a := by
  refine le_of_tendsto ((h.closed_left.tendsto_strictBetween_atBot
    h.reg_left h.le_left hy).len.sub_const (len x)) ?_
  exact .of_forall fun t => (h.count_le t).trans (sub_le_sub (len_mono
    (h.closed_right.opt_strictBetween h.reg_right h.le_right t).hi) le_rfl)

lemma reg (hy : D.reg y) (hr : len y - len x = len b - len a) : E.reg b := by
  have hp := h.closed_right.opt_strictBetween h.reg_right h.le_right
  have ht : Tendsto (E.strictBetween a b) atBot (nhds b) := by
    have ht := h.closed_left.tendsto_strictBetween_atBot h.reg_left h.le_left hy
    rw [tendsto_iff_dist_tendsto_zero] at ht ⊢
    refine squeeze_zero (fun _ => dist_nonneg) (fun t => ?_) ht
    rw [dist_rank_of_le (hp t).hi, dist_rank_of_le
      (h.closed_left.opt_strictBetween h.reg_left h.le_left t).hi]
    linarith only [hr, h.count_le t]
  refine (h.closed_right.limit ht
    (tendsto_const_nhds (x := D.d y - D.d x + E.d a)) ?_).1
  filter_upwards [eventually_le_atBot 0] with t ht
  refine ⟨(hp t).reg, ?_⟩
  have hi := (D.le_callBetween hy h.le_left le_rfl t).trans (h.call_le t)
  rw [hr, ← (hp t).eqBetween] at hi
  linarith only [hi, mul_le_mul_of_nonpos_left (len_mono (hp t).hi) ht]

lemma put_le (hy : D.reg y) (hr : len y - len x = len b - len a)
    (t : ℝ) :
    E.putBetween a b t ≤ D.putBetween x y t := by
  rw [← sub_nonpos, ← sub_zero (0 : ℝ)]
  refine ge_of_tendsto ((h.closed_right.tendsto_putBetween h.reg_right h.le_right (h.reg hy hr)).sub
    (h.closed_left.tendsto_putBetween h.reg_left h.le_left hy)) ?_
  filter_upwards [eventually_le_atBot t] with s hs
  unfold putBetween
  rw [hr]
  linarith only [h.antitone_call_sub hs]

lemma d_le (hy : D.reg y) (hr : len y - len x = len b - len a) :
    D.d y - D.d x ≤ E.d b - E.d a := by
  have h' := h.put_le hy hr 0
  unfold putBetween at h'
  linarith only [h', h.call_le 0]

end Fewer
end OAI.NumberTheory.BSD.Degree
