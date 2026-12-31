module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gravity
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt

/-!
# Growth estimates on the gravitational jet expressions

Tameness at nondegenerate (but not necessarily bounded or uniformly
nondegenerate) metrics.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gravity

set_option autoImplicit false

@[expose] public section

open scoped VacuumCollapse.Extensions.Matrix

open EAlg WJ Matrix Ultra
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "T" => V 4
local notation "G" => Ten ℝ

/-- Lower bound (up to budget) on absolute value of determinant. -/
def Nondeg (b : Budget) (g : Hy G) : Prop := 1 ≲[b] (mat g).det

/-- All-jet estimates up to an arbitrary loss budget, for use with
`AllJetAt.comp_left`, `AllJetAt.fderiv`. -/
class UltraAPI : Prop where
  ein_all {b : Budget} {g : Hy (Jet2 G)} :
    ‖g‖ ≲[b] 1 → Nondeg b g.1.1 → AllJetAt b 1 (ein 0) g
  chr_all {b : Budget} {g : Hy (Jet1 G)} :
    ‖g‖ ≲[b] 1 → Nondeg b g.1 → AllJetAt b 1 chr g
  linA_all {b : Budget} {x : Hy (G × Block)} :
    ‖x‖ ≲[b] 1 → Nondeg b x.1 →
      AllJetAt b 1 (fun y => linA y.1 y.2) x
  linB_all {b : Budget} {x : Hy (Jet1 G × Jet1 Block)} :
    ‖x‖ ≲[b] 1 → Nondeg b x.1.1 →
      AllJetAt b 1 (fun y => linB y.1 y.2) x
  linC_all {b : Budget} {x : Hy (T × Jet2 G × Jet2 Block)} :
    ‖x‖ ≲[b] 1 → Nondeg b x.2.1.1.1 →
      AllJetAt b 1 (fun y => linC y.1 y.2.1 y.2.2) x

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gravity
