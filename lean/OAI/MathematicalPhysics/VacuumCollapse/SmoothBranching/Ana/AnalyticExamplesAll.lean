module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.Datum

/-!
# Analytic examples, retaining all-orders data

Refinement for the option of restricting to all orders in
the initial-data topologies of Aa1.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana

set_option autoImplicit false

@[expose] public section

def AnalyticExamplesAll (v : Set (ℝ × V 3 × Data)) : Prop :=
  AnalyticExamples {x | x ∈ v ∧ ∀ j, Strong j x.1 x.2.1 x.2.2 ∧ Wide j x.2.2}

theorem AnalyticExamplesAll.base {v} (h : AnalyticExamplesAll v) : AnalyticExamples v := by
  obtain ⟨m, hm, d, e, R, hd, he, w⟩ := h
  exact ⟨m, hm, d, e, R, hd.1, he.1, w⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana
