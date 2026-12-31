module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Nominal

/-!
# Hull of a raw support; geometry for a path inverse at zoom
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell

set_option autoImplicit false

@[expose] public section

open scoped Extensions.Matrix
open ZoomCalc Ultra
open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable [Zoom]

/-- Hull of a set varying over ultrafilter indices, in the compact-response
coordinates. -/
def hull (W : Hy (Set (V 4))) : Set (KV 4) :=
  {x | ∃ y : Hy (V 4), Reads x y ∧ Ev (y ∈ W)}

def PathZone [Respond] (h a : K) (e : ℝ) (W D : Hy (Set (V 4))) (gd : KFieldM) : Prop :=
  0 < e ∧ 0 < h ∧ High 0 h ∧
  ∃ hr ar θ : Hy ℝ, ∃ g : Hy FieldM,
    Reads h hr ∧ Reads a ar ∧ (∃ t : K, Reads t θ ∧ ExactPrice e t) ∧
    Ev (Basin hr θ W D ∧ NomCap hr ar θ g) ∧
    ModelsOn gd g kBelt ∧ RateZ g kBelt 0 e

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell
