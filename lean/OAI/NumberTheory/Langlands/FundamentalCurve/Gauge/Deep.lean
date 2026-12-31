module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lock
public import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge.Fare
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalBounds

/-! Gauge displacement and lock ideals. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Gauge

open ArithmeticIntersections Arith Filter
open scoped Ac Topology

variable {R : Arith}

open MeasureTheory

/-- Displacement test, depending only on cokernel and target rank. -/
def Deep (X : R.C) (b : ℝ) (v : R.Place) (s : ℝ) : Prop :=
  ∀ e : v.Eval, b*s ≤ e.trace X s

variable {v : R.Place} {s b : ℝ}

lemma Deep.iso [TraceKit R] {X Y} (h : Deep X b v s) (e : IsoA X Y) : Deep Y b v s :=
  fun d => (h d).trans_eq (d.trace_iso e s)

lemma Sent.deep_iff [TraceKit R] {S : Arith} {F : AF S.C R.C} {f : Gauge S} {g : Gauge R}
    (h : Sent F f g) :
    Deep g.U.quot g.B.rank v s ↔ Deep (F f.U.quot) f.B.rank v s := by
  rw [h.rank]
  exact ⟨fun i => i.iso h.iso.some.symm, fun i => i.iso h.iso.some⟩

lemma bill_ideal (I : R.Ideal) (X : R.C) :
    (ofIdeal I).bill X = R.deg (X ⊗ₒ I.quot) := by
  rw [bill, show (ofIdeal I).B.rank = 1 from R.rank_unit, div_one]
  rfl

variable [SlopeTensor R]

lemma Below.trace {f : Gauge R} {I : R.Ideal}
    (h : f.Below (ofIdeal I)) (e : v.Eval) (hs : 0 ≤ s)
    (k : ENNReal.ofReal s ≤ e.loss I.quot) : f.B.rank * s ≤ e.trace f.U.quot s := by
  have a := e.trace_le_of_epic (Sb.quotOfLE_epic ((below_ideal ..).mp h)) s
  have t : e.trace I.quot s = s :=
    (ENNReal.ofReal_eq_ofReal_iff (e.trace_nonneg ..) hs).mp
      ((I.trace_quot e s).trans (min_eq_left k))
  rw [I.trace_act, t] at a
  exact a

lemma below_lock_iff (f : Gauge R) (hs : 0 ≤ s) :
    f.Below (ofIdeal (v.lock s)) ↔ Deep f.U.quot f.B.rank v s := by
  refine ⟨fun h e => h.trace e hs (v.loss_lock _ hs).ge, fun h => ?_⟩
  rw [below_iff_gap, gap, pair_bill, ideal_mass, bill_ideal, v.mass_lock hs,
    v.integral_lock _ hs, sub_nonpos, le_div_iff₀ f.pos]
  calc
    _ = ∫ _ : v.Eval, f.B.rank * s ∂v.rawLaw := by
      rw [integral_const, v.real_rawLaw, smul_eq_mul]; ring
    _ ≤ _ := integral_mono (integrable_const _)
        ((Place.Eval.continuous_trace v _ s).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) h

end OAI.NumberTheory.Langlands.FundamentalCurve.Gauge
