module

public import OAI.NumberTheory.Langlands.EN.Metric

/-!
# Finite sorting formula

P7 EN7, interface for use in ultralimits.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.EN

variable {K : LabelKit} {G : Geo K}

/-- Sort two states by grading at time t. -/
def sortAt (A : ALab K) (x y : State G A.lab) (t : ℝ) : State G A.lab × State G A.lab :=
  gradeAt (push (ALab.Flag.diff A).coord (x ⊗ₑ y)) t

/-- EN7 consequence: sort at finite time whenever both inputs
are emitters in a window of that width. -/
class SortTheorem : Prop where
  sortAt_eq [EmMetricTheorem] {K : LabelKit} {G : Geo K} [Control G] [Split G]
      {A : ALab K} {a b : ℝ} (h : a ≤ b) (x y : Em G A)
      (hx : x ∈ Set.Icc (Em.c G A a) (Em.c G A b))
      (hy : y ∈ Set.Icc (Em.c G A a) (Em.c G A b)) :
    sortAt A x.state y.state (b-a) = ((x ⊓ y).state, (x ⊔ y).state)

export SortTheorem (sortAt_eq)

end OAI.NumberTheory.Langlands.EN
