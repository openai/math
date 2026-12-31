module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WireSys
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.WireSys.MetricClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber

/-!
# Rational generation of the arithmetic wire core
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

variable {R : Arith} {A : R.B}

theorem rat_image_iff (p : Bundle.Cut A) :
    Bundle.Rational A p ↔ ∃ (B : R.B) (f : Mor B A), p = (R.gen.map f).range := by
  constructor
  · rintro ⟨U, rfl⟩
    let q := Bundle.fiber A U
    let B := Bundle.sub A U q.incl q.incl_monic q.range_incl.symm
    refine ⟨B.inB, U.incl, ?_⟩
    exact ((Bundle.fiber_range B A U.incl).symm.trans (by rw [Sb.range_incl])).symm
  · rintro ⟨B, f, rfl⟩
    exact Bundle.rational_range B A f

theorem core_le_of_metricClosed [IsDense R]
    (U : (R.wireOver (TFun.id R.B)).Sub) (h : U.MetricClosed)
    (p : Bundle.Cut A) : U.mem (X := A) p := by
  refine closure_minimal (s := {p | Bundle.Rational A p}) ?_ (h A) (Bundle.dense A p)
  intro q hq
  obtain ⟨B, f, rfl⟩ := (rat_image_iff q).mp hq
  rw [← Mor.push_top]
  exact U.map f U.top

theorem core_mem [IsDense R] {W : WireSys R.B}
    (e : (R.wireOver (TFun.id R.B)).Emb W) (U : W.Sub) [U.sys.Complete]
    (p : (R.wireOver (TFun.id R.B)).pred A) : U.mem (e p) :=
  core_le_of_metricClosed (A := A) (e.comap U) (e.metricClosed_comap U.metricClosed_of_complete) p

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
