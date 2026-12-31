module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Solution.PhysicalSolution

/-!
# Common region
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
open Set
open scoped ContDiff

open SmoothBranching

/-- Region marked with emitter parameterizations. -/
structure Source extends Region where
  emit : Bool → ℝ → M
  a : Bool → ℝ

/-- The region occurs in the solution, via an open isometric embedding carrying both
marked curves to the corresponding emitters. Thus if one source embeds in each
of a family of solutions we have a common region. -/
def Source.Embeds (X : Source) (s : Solution) (k : ℕ∞ω) : Prop :=
  X.Regular k ∧ IsConnected X.U ∧ X.a = s.a ∧
    ∃ f, X.g.IsoEmb s.g k X.U s.R f ∧
      ∀ d, ∀ t ∈ s.I d, X.emit d t ∈ X.U ∧ f (X.emit d t) = s.emit d t

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
