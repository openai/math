module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Morn
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.WeylFar

/-!
# Raw model for the outer stationary belt of Morn

We need to know that the vacuum metric has projective tail data of
a particular kind; namely, that it matches a response metric, with
sources and exact conservation as in `FarSource`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Morn

set_option autoImplicit false

public section

open scoped Extensions.Matrix

open Ultra ZoomCalc Ell
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

class RawLit [Request] [Design] [Block] [Morn] [Respond] : Prop where
  sources : ∃ (S : Hy FieldM) (H : Hy FieldV),
    Ev (FarSource h holeSpin S H) ∧
    ModelsOn lit (cr h holeSpin 0 S H) (outer 4.5) ∧
    TameZ (cr h holeSpin 0 S H) (outer 4.5)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Morn
