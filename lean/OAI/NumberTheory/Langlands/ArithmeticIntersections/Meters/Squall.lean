module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Console
public import OAI.NumberTheory.Langlands.LMS.Disintegration.Rel.IntegratedLaw

/-!
# Relative Gaussian displacements
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


open Arith Measurements Filter ProbabilityTheory

variable [HaveSys] {R : Arith} {v : R.Place} {A : Row R.B}

/-- Aggregate and evaluated Gaussian laws. -/
structure Squall (x y : v.system A) : Prop where
  aggregate : Snow x y
  sample (e) : Snow (v.sections.rep x e) (v.sections.rep y e)

lemma squall {x y : v.system A}
    (q : ∀ e, Snow (v.sections.rep x e) (v.sections.rep y e))
    (d : ∀ e, dist (v.sections.rep x e) (v.sections.rep y e)^2 = dist x y ^ 2) :
    Squall x y := by
  refine ⟨(v.sections.rel_rep x).integrated_displacement (v.sections.rel_rep y)
    (.of_forall fun e => ?_), q⟩
  rw [q e,d e]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

