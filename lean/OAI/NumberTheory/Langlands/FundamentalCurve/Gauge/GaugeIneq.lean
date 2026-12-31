module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalBounds
import OAI.NumberTheory.Langlands.AFExact

/-!
# Gauge inequalities

For a gauge U ⊆ B realized with depth between s and t,
probe X with ker(X⊗B → X⊗(B/U)).
Initial sleeve (tangent) rank of this object is bounded above and below
by using finite windows at s and t. We only need lossy inequalities
since high tensor powers amplify (Calibration).
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Gauge

open ArithmeticIntersections Arith Filter Set
open scoped Ac Topology

variable {R S : Arith}

/-- Test object: image of tensor with gauge inclusion. -/
@[expose] def probe (g : Gauge R) (X : R.C) : R.C :=
  (X ◁ₐ g.U.proj).ker.obj

variable [SlopeTensor S] {g : Gauge R} {i : TMap R S} {v : S.Place} {e : v.Eval} {s t : ℝ}
    (hb : g.Between i e s t) (hi : ∀ A, S.rank (i.g A) = R.rank A)

theorem short (g : Gauge R) (X : R.C) :
    ShortExactA (X ◁ₐ g.U.proj).ker.incl (X ◁ₐ g.U.proj) :=
  ⟨(Sb.short _).monic, Mor.exact_ker _, (R.rightExact_left X).map_epic g.U.short.epic⟩

theorem eval_slope_tensor (i : TMap R S) (e : v.Eval) (X Y : R.C) (u : ℝ) :
    e.slope (i.c (X ⊗ₒ Y)) u = e.slope (i.c X) u * e.slope (i.c Y) u :=
  (e.slope_iso (i.tc.mul X Y).symm u).trans (e.slope_tensor ..)

include hi in
theorem eval_slope_bundle (e : v.Eval) (A : R.Bundle) (u : ℝ) :
    e.slope (i.c A.obj) u = A.rank :=
  (e.slope_bundle (i.bundle A) u).trans (hi _)

include hi in
theorem eval_trace_tensor_bundle (e : v.Eval) (X : R.C) (A : R.Bundle) (u : ℝ) :
    e.trace (i.c (X ⊗ₒ A.obj)) u = A.rank * e.trace (i.c X) u := by
  rw [e.trace_iso (i.tc.mul ..).symm, e.trace_iso (tBraid ..)]
  exact (e.trace_tensor_bundle (i.bundle A) _ _).trans
    (congrArg (· * _) (hi _))

namespace Between

include hb hi

theorem slope_quot {u : ℝ} (hu : 0 ≤ u) (hus : u < s) :
    e.slope (i.c g.U.quot) u = g.B.rank := by
  apply e.slope_eq_of_trace _ _ hu hus
  · exact (e.slope_le_of_epic (i.exactC.map_epic g.U.short.epic) 0).trans
      (eval_slope_bundle hi e g.B 0).le
  · rw [hb.lower, max_eq_left (hu.trans hus.le)]

theorem trace_tensor_eq (X : R.C) (hs : 0 ≤ s) :
    e.trace (i.c (X ⊗ₒ g.U.quot)) s = e.trace (i.c (X ⊗ₒ g.B.obj)) s := by
  rw [← e.integral_slope, ← e.integral_slope,
    ← intervalIntegral.integral_of_le hs, ← intervalIntegral.integral_of_le hs]
  apply intervalIntegral.integral_congr_uIoo
  rw [uIoo_of_le hs]
  intro u hu
  rw [eval_slope_tensor, eval_slope_tensor, hb.slope_quot hi hu.1.le hu.2,
    eval_slope_bundle hi]

omit hi in
theorem done_tensor (X : R.C) : e.Done (i.c (X ⊗ₒ g.U.quot)) t := by
  rw [e.done_iff, eval_slope_tensor, (e.done_iff ..).mp hb.upper, mul_zero]

/-- Upper bound on tangent rank of the probe. -/
theorem probe_le (X : R.C) (hs : 0 ≤ s) :
    e.slope (i.c (g.probe X)) 0 ≤ g.B.rank * e.slope (i.c X) s := by
  refine le_of_tendsto (e.tendsto_trace_div _) ?_
  filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d)
  rw [div_le_iff₀ hd]
  calc
    _ ≤ e.trace (i.c (X ⊗ₒ g.B.obj)) (d + s) - e.trace (i.c (X ⊗ₒ g.U.quot)) s :=
      le_sub_iff_add_le.mpr (e.trace_short_add (i.exactC (short g X)) hd.le hs)
    _ ≤ _ := by
      rw [hb.trace_tensor_eq hi X hs, eval_trace_tensor_bundle hi,
        eval_trace_tensor_bundle hi, ← mul_sub, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ g.pos.le
      simpa only [add_sub_cancel_right] using
        (e.trace_sub_bounds (i.c X) hs (le_add_of_nonneg_left hd.le)).2

/-- Lower bound on tangent rank of the probe. The loss factor suffices. -/
theorem le_probe (X : R.C) {u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u) :
    g.B.rank * e.slope (i.c X) u * (u - t) ≤ e.slope (i.c (g.probe X)) 0 * u := by
  calc
    _ ≤ g.B.rank * (e.trace (i.c X) u - e.trace (i.c X) t) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (e.trace_sub_bounds _ ht htu).1 g.pos.le
    _ ≤ e.trace (i.c (X ⊗ₒ g.B.obj)) u - e.trace (i.c (X ⊗ₒ g.U.quot)) u := by
      rw [mul_sub, ← eval_trace_tensor_bundle hi e _ g.B,
        ← eval_trace_tensor_bundle hi e _ g.B]
      apply sub_le_sub_left
      refine le_trans ?_ (e.trace_le_of_epic (i.exactC (short g X)).epic t)
      exact (ENNReal.ofReal_le_ofReal_iff (e.trace_nonneg ..)).mp
        ((e.trace_le_loss ..).trans (hb.done_tensor X))
    _ ≤ e.trace (i.c (g.probe X)) u :=
      sub_le_iff_le_add.mpr (e.trace_short (i.exactC (short g X)) u)
    _ ≤ _ := (e.trace_bounds _ (ht.trans htu)).2

end Between
end OAI.NumberTheory.Langlands.FundamentalCurve.Gauge
