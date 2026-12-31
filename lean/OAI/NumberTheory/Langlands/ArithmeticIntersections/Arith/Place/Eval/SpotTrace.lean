module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.Spot
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Watch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileAPI
public import OAI.NumberTheory.Langlands.Serre.AbelDefs
import OAI.NumberTheory.Langlands.SerreLength
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.LocalEvalLength
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window

/-!
# Watch at a positive-duration evaluation window

Realize by local reduction then quotient by null-length torsion.
This is the ambient counterpart to a residue watch at zero duration.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

variable {R : Arith} {v : Place R} (e : v.Eval)

@[expose] public def atTrace (t : ℝ) (X : R.C) := e.trace X t


public theorem Strict.strictAt_trace {e : v.Eval} {A B f} (h : e.Strict A B f) (t : ℝ) :
    A.StrictAt B (e.atTrace t) f := by
  refine ⟨h.rat,?_⟩
  exact le_antisymm
    (ENNReal.ofReal_eq_zero.mp (bot_unique ((e.trace_le_loss _ t).trans h.loss.le)))
    (e.trace_nonneg ..)

variable [TraceKit R]

public theorem exists_watch_trace [Serre.Available.{0}] {t : ℝ} (ht : 0 ≤ t) :
    ∃ w : Watch R, w.scale = t ∧ w.read = e.atTrace t := by
  let F := v.torsSub.lift (v.reduce 0 t) (fun X => v.isLocal_reduce 0 t X)
  have hf : F.RightExact := v.reduce_rightExact 0 t
  let Q := e.length.serre.quo
  let : Measured Q.cat :=
    ⟨Q.length e.length (fun _ => id), Q.length_faithful _ _ (fun _ => id)⟩
  have h (X) : Langlands.len Q.cat (Q.F (F X)) = e.trace X t := by
    change e.len (v.reduce 0 t X) = _
    rw [TraceKit.len_reduce,sub_zero]
  refine ⟨{ D := Q.cat
            F := F.seq Q.F
            scale := t
            rank_bundle := ?_
            rightExact := hf.seq Q.exact.rightExact }, rfl, funext h⟩
  intro X _
  calc _ = _ := h X
       _ = R.rk X * max t 0 := TraceKit.trace_bundle e (Bundle.of X) t
       _ = _ := by rw [max_eq_left ht, mul_comm]

public theorem strict_iff_trace {A B f} :
    e.Strict A B f ↔ ∀ t, 0 < t → A.StrictAt B (e.atTrace t) f := by
  refine ⟨fun h t _ => h.strictAt_trace t, fun h => ⟨(h 1 one_pos).rat,?_⟩⟩
  unfold loss
  refine bot_unique (iSup_le fun t => ?_)
  have z : e.trace (A.domain B f).quot t = 0 := by
    rcases le_or_gt t 0 with ht|ht
    · exact TraceKit.trace_of_nonpos e _ ht
    · exact (h t ht).eq
  rw [z,ENNReal.ofReal_zero]
  exact le_rfl

public theorem obsRank_trace (A B : R.Bundle) (f) {t : ℝ} (ht : 0 ≤ t) :
    A.obsRank B (e.atTrace t) f = t * e.q A B f t := by
  unfold Bundle.obsRank atTrace
  rcases ht.eq_or_lt with rfl|ht
  · rw [zero_mul, TraceKit.trace_of_nonpos _ _ le_rfl, TraceKit.trace_of_nonpos _ _ le_rfl,
      sub_self]
  · rw [q,reducedRank,ite_eq_left ht,mul_div_cancel₀ _ ht.ne']

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval
