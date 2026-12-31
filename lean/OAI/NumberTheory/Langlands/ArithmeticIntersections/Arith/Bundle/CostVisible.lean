module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Degree
public import OAI.NumberTheory.Langlands.Degree.LovaszDefs
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.CostPassMap

/-! Visibility of cuts at finite cost. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open Filter MeasureTheory

variable {R : Arith} [Coherent R] {A : R.Bundle} {F : Score A.Cut}

theorem rational_ae (h : A.degree.lovasz F ≠ ⊥) :
    ∀ᵐ t ∂volume, A.Rational (F.ge t) :=
  (Degree.ae_level_of_ne_bot h).mono fun _ => d_ne_bot.mp

theorem visible_ge (h : A.degree.lovasz F ≠ ⊥) (t : ℝ) :
    A.Visible (F.ge t) := by
  obtain ⟨u,_,hu,ht⟩ := (Measure.dense_of_ae (rational_ae h)).exists_seq_strictMono_tendsto t
  exact mem_closure_of_tendsto ((F.tendsto_ge_left t).comp (tendsto_nhdsWithin_iff.mpr
    ⟨ht,Eventually.of_forall fun n => (hu n).1⟩)) (Eventually.of_forall fun n => (hu n).2)

theorem visible_gt (h : A.degree.lovasz F ≠ ⊥) (t : ℝ) :
    A.Visible (F.gt t) :=
  isClosed_closure.mem_of_tendsto (F.tendsto_ge_right t)
    (Eventually.of_forall (visible_ge h))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
