module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ExecRay

/-!
# FEAS computation of a screen pair at specified spin
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped Extensions.Matrix

open Set Filter Bichar
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed
sb_fix_matrix

open Ultra Feas CPU
open Param (YY)
open Ultra.Budget (level)

class ExecScreen : Prop where
  comp_screen [Session] {p : Precision} {W : Work} {G : Var (Mat 4 4)}
      {q : Var (V 2)} {φ : Var ℝ}
      (hG : Comp (plan p) W G) (hq : Comp (plan p) W q) (hφ : Comp (plan p) W φ)
      (h : ∀ [Point], Active W →
        (∃ G₀ : Hy (Mat 4 4), Ev (Sliced G₀) ∧ NearStd YY G₀ G) ∧
        ‖q‖ ≲[level YY] 1 ∧ φ ≲[level YY] 1) :
    Comp (plan p) W (Frame.screen G q φ)

export ExecScreen (comp_screen)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame
