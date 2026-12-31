module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Iris
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Lantern

/-!
# The AF end and reciprocal geometry

Interface with the chamber of the reflecting construction (ADS rattach).

We have two stationary comparisons near infinity, for use in *both*
directions each:

* the asymptotically flat end of the pilot;
* the reference Kerr chamber, modified by a small gauge transformation.

They agree closely even after compactification. In this file we compare
them in the far region only (`Lantern`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Ultra
open scoped ContDiff
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open ZoomCalc Harbor

class Bright [Request] [Design] [Block] [Iris] [Iris.Mass] : Prop where
  lights : ∃ B J : Hy Lantern,
    Ev (B.Good ∧ J.Good ∧ Lantern.Reference holeSpin J ∧ B.mass = Iris.Mass.value) ∧
    ModelsOn Iris.star B.g Iris.endDom ∧
    TameZ B.g Iris.endDom ∧
    Lantern.Near thin (h ^ 2) B J ∧
    Lantern.NearModel thin holeSpin J

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell
