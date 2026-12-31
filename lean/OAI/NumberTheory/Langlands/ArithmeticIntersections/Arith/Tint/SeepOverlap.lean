module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Record
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tint.Seep
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.StateValue
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TintEval
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RkLength
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation

/-!
# Seepage via full overlap
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tint

open ArithmeticIntersections Arith _root_.MeasureTheory Filter TimeGroup
open scoped Ac


open Place

variable {R : Arith} {v : R.Place} {A : R.Bundle} {x y : A.Cut}
  {s : Specialization v}

theorem seeps_of_trace {a : v.Lat R.unit} (ha : a ≤ 0)
    (hs : ∀ e : v.Eval, ∀ x y : v.Lat R.unit,
      e.value (x ⊔ y) = max (e.value x) (e.value y))
    (hx : A.Rational x)
    (he : ∀ᵐ e ∂v.law, e.trace (A.sat x ⊔ A.sat y).quot (-e.value a) =
      -e.value a * (A.rank - Ranked.rk x)) :
    Seeps a.form (A.sat x) (A.sat y) := by
  rw [seeps_iff_loss ha,loss_integral ha hs,loss_integral ha hs]
  refine congrArg (· * v.weight) (integral_congr_ae ?_)
  filter_upwards [he] with e he
  rw [he, Eval.trace]
  have hd := (e.value_mono ha).trans_eq e.value_zero
  have : IsBundle (A.sat x).quot := hx.isSat.2
  have k := e.isState.reduce (- -e.value a) 0 (.of (A.sat x).quot)
  refine Eq.trans ?_ k.symm
  rw [width,zero_sub,neg_neg, max_eq_left (neg_nonneg.mpr hd),
    A.rank_eq_rk]
  change _ = R.rk (A.sat x).quot * _
  rw [R.rk_quot, ← A.rank_fiber, hx.fiber_sat]
  exact mul_comm ..

theorem seeps_of_overlap {a : v.Lat R.unit} (ha : a ≤ 0)
    (hs : ∀ e : v.Eval, ∀ x y : v.Lat R.unit,
      e.value (x ⊔ y) = max (e.value x) (e.value y))
    (hr : s.Rat) (hx : A.Rational x) (hy : A.Rational y)
    (he : ∀ᵐ e ∂v.law, e.overlap s (-e.value a) A x y =
      -e.value a * (A.rank - Ranked.rk x)) :
    Seeps a.form (A.sat x) (A.sat y) := by
  have h : OverlapRecord A x y (A.sat x ⊔ A.sat y).quot :=
    ⟨hx,hy,⟨.refl _⟩⟩
  refine seeps_of_trace ha hs hx ?_
  filter_upwards [he] with e he
  rw [h.trace e hr,he]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tint
