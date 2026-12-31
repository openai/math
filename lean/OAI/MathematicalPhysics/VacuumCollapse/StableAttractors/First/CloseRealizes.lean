module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.VacDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ReductionWheel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CovSpectrum
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CovPlane
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Run

/-!
# Deterministic conclusion of the correction step

End of [V] D12.

Companion to `Solve.Rough`: that predicate concerns the disk as a whole (including
continuity, linear solvability); this one gives at any point the Einstein equation
with cap and quantitative comparisons. `Spectrum.HasLine`: moments of `a` match
the frozen Gaussian prescription along short lines. The jets of `a` are controlled
at all fixed orders, while the metric itself has only finite order control.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false

@[expose] public section
noncomputable section

open Red

attribute [local instance] Run.curr
variable [Cut] [Run]

/-- Features of the corrected metric used for directional-flow comparison and
the curvature tests. The increment times frequency agrees to power gain with a
shadow field having short-line moment tests. -/
structure Realizes (u : ℋ (X 4)) (c : ℋ Cell) (a : ℋ Met) : Prop where
  ein : Ev (E c.g = cap (anchor u).ref c)
  stress : ∃ e < (0 : ℝ), ∀ x : ℋ (X 4),
    N.Bd e (cap (anchor u).ref c x - (wheel u).S x)
  size (x : ℋ (X 4)) : Ev (x ≠ 0) →
    N.g.Sym ⊤ a x (fun _ => freq / len x) 1
  line : Spectrum.HasLine N (spectrum (wheel u)) a
  match_jet : ∃ e < (0 : ℝ), ∀ x : ℋ (X 4), Ev (x ≠ 0) →
    N.g.Sym ↑(baseReg - 50) (freq • (c.g - (wheel u).g) - a) x
      (fun _ => freq / len x) (freq ^ e)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
