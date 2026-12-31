module

public import OAI.NumberTheory.Langlands.GapEvalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TangentAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalReading

/-!
# Proof of the tangent gap identification
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

open FundamentalCurve Filter Topology
open scoped Ac

variable {R : Arith} {v : R.Place}
    (e : v.Eval) (s : Specialization v)

theorem tendsto_window_gap {X} [SlopeKit R] [EvalPointKit R] (U V : Sb X) :
    Tendsto (fun d => e.gap ((v.reduce (-d) 0).sub U) ((v.reduce (-d) 0).sub V) / d)
      (𝓝[>] 0) (𝓝 (readGap e.point U V)) := by
  simp_rw [e.window_gap, zero_sub, neg_neg, fun d => (e.read_trace d).gap_eq U V, sub_div]
  rw [e.point.read.gap_eq,e.point_apply,e.point_apply]
  exact (e.tendsto_trace_div _).sub (e.tendsto_trace_div _)

variable [s.Good] [TangentAPI] {A : R.Bundle} {Y Z : A.Cut}

theorem continuous_tanGap_pair (A : R.Bundle) :
    Continuous (Function.uncurry (e.tanGap s A)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  refine tendsto_iff_dist_tendsto_zero.mpr ?_
  have h (u v u' v' : A.Cut) :
      e.tanGap s A u v - e.tanGap s A u' v' ≤ dist u u' + dist v' v := by
    have b (u v) := (e.tanGap_bound s A u v).trans (gap_le_rdist ..)
    change ∀ u v, _ ≤ dist u v at b
    linarith only [b u u',b v' v,e.tanGap_triangle s A u u' v,e.tanGap_triangle s A u' v' v]
  apply squeeze_zero (g := fun q => dist q.1 p.1 + dist q.2 p.2) (fun _ => dist_nonneg)
  · intro q
    rw [Real.dist_eq, abs_sub_le_iff]
    constructor
    · rw [dist_comm q.2]
      exact h ..
    · rw [dist_comm q.1]
      exact h ..
  · simpa using (tendsto_iff_dist_tendsto_zero.mp (continuous_fst.tendsto p)).add
      (tendsto_iff_dist_tendsto_zero.mp (continuous_snd.tendsto p))

theorem point_spGap_of_spRat [SlopeKit R] [EvalPointKit R]
    (hs : ∀ d y, A.Rational y → s.sp (-d) 0 A y = v.spRat (-d) 0 A y)
    (hy : A.Visible Y) (hz : A.Visible Z) :
    e.point.spGap A Y Z = e.tanGap s A Y Z := by
  refine visible_pair hy hz (f := fun u v => e.point.spGap A u v)
    (e.point.continuous_spGap A continuous_fst continuous_snd) (e.continuous_tanGap_pair s A) ?_
  intro y z hy hz
  rw [e.point.spGap_eq hy hz]
  refine tendsto_nhds_unique ?_ (e.tendsto_tanGap s A y z)
  simp_rw [winGap, fun d => hs d _ hy, fun d => hs d _ hz]
  exact e.tendsto_window_gap ..

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval
