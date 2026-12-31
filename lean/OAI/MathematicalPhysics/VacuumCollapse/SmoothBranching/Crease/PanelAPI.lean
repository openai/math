module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.Panels
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManNullDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CreaseObstructionDefs

/-!
# Smooth-horizon patches

See Ik2.1; also supporting the non-creased construction.
`M` is an open past set relative to `P`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease

set_option autoImplicit false
public section

open Set Filter
open scoped Matrix Topology ContDiff

class PanelAPI : Prop where
  /-- From the compact parameterizations in `Param`, panels of full measure.
  (The `Panels` conclusion also implies relative openness.) -/
  of_param {N : Mfd 4} {g : Lor N} {P M H : Set N} :
    g.Regular ∞ P → IsOpen M → g.PastSet P M → H = P ∩ frontier M → Param g P H →
      ∃ U ⊆ H, g.Panels M U ∧ N.Null 3 (H \ U)
  /-- Panels from a cover by immersed patches, with causal tangent directions. -/
  panels_of_patches {N : Mfd 4} {g : Lor N} {P M H : Set N} :
    g.Regular ∞ P → IsOpen M → g.PastSet P M →
    H ⊆ P ∩ frontier M →
    (∀ y ∈ H, ∃ (S : Mfd 3) (F : S → N) (x : S),
      CdAt S N ∞ F x ∧ F x = y ∧ (∀ᶠ z in 𝓝 x, F z ∈ H) ∧
      Function.Injective (jac S N F x).mulVec ∧
      ∃ v ≠ 0, g.causal y (jac S N F x *ᵥ v)) →
    g.Panels M H
  /-- On any smooth patch of the boundary, a causal tangent is orthogonal to the patch. -/
  orthogonal {N : Mfd 4} {g : Lor N} {P M : Set N} {k}
    (hg : g.Regular k P) (ho : IsOpen M) (hp : g.PastSet P M)
    {m} {S : Mfd m} {F : S → N} {a : S} {v : V m}
    (hF : CdAt S N 1 F a) (hn : ∀ᶠ z in 𝓝 a, F z ∈ P ∩ frontier M)
    (hv : g.causal (F a) (jac S N F a *ᵥ v)) (w : V m) :
    bil (g.mat (F a)) (jac S N F a *ᵥ v) (jac S N F a *ᵥ w) = 0

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease
