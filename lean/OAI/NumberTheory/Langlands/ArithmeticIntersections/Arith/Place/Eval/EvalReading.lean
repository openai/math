module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.ArithEvalGap
public import OAI.NumberTheory.Langlands.FundamentalCurve.ReadGap
public import OAI.NumberTheory.Langlands.FundamentalCurve.Probe
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalCat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Window readings at evaluations
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

open FundamentalCurve
open scoped Ac

variable {R : Arith} {v : Place R} (e : v.Eval)

theorem read_reduce (a b : ℝ) :
    IsReading (fun X => e.len (v.reduce a b X)) := by
  let F := v.torsSub.lift (v.reduce a b) (v.isLocal_reduce a b)
  have hr : F.RightExact :=
    AF.RightExact.of_seq (v.reduce_rightExact ..) v.torsSub.incl_faithful
  -- use e.length when available
  let l : Length v.Tors ℝ := {
    toFun X := e.len (v.forget X)
    zero := by change e.len 0 = _; rw [← e.eLength_toReal,e.eLength.zero,ENNReal.toReal_zero]
    nonneg X := e.len_nonneg _
    add h := e.len_exact (v.forget_local _) ⟨h.monic,h.exact,h.epic⟩
  }
  exact isReading l hr

variable [TraceKit R]

theorem read_trace (t : ℝ) : IsReading (fun X => e.trace X t) := by
  simpa [e.len_reduce] using e.read_reduce 0 t

theorem spectator_trace (t : ℝ) : Spectator (fun X => e.trace X t) :=
  (Spectator.left_iff (e.read_trace t)).mpr fun X Y _ =>
    e.trace_tensor_bundle (Bundle.of X) Y t

theorem probe_trace (t : ℝ) : IsProbe (fun X => e.trace X t) (max t 0) :=
  ⟨e.read_trace t, fun X _ => (e.trace_bundle (Bundle.of X) t).trans (mul_comm ..)⟩

theorem window_len {X} (U : Sb X) (a b : ℝ) :
    e.len ((v.reduce a b).sub U).obj = rkSub (fun Y => e.trace Y (b-a)) U := by
  have h := v.reduce_rightExact a b U.short.exact U.proj_epic
  rw [(e.read_trace _).rkSub_eq, ← e.len_reduce, ← e.len_reduce]
  apply eq_sub_of_add_eq
  symm
  exact e.len_exact (v.isLocal_reduce ..) ⟨Sb.incl_monic _,ExactA.iff_range.mpr
    (by rw [Sb.range_incl]; exact h.1.range),h.2⟩

theorem window_gap {X} (U V : Sb X) (a b : ℝ) :
    e.gap ((v.reduce a b).sub U) ((v.reduce a b).sub V) =
      readGap (fun Y => e.trace Y (b-a)) U V := by
  rw [e.gap_eq (v.isLocal_reduce ..),← (v.reduce_rightExact a b).sub_sup,
    e.window_len,e.window_len,readGap]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval
