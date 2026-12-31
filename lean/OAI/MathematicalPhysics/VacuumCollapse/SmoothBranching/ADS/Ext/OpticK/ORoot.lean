module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllAxialK

/-!
# Future null Hamiltonian

In coordinates with `dt` timelike and future vectors having positive time
component, write a future null covector as `(-E,p)`; `E` is here `root`
of the covariant metric and spatial momentum. Indeed with `a,b,c` from the
inverse form on `dt` and `(0,p)`, choose the root of
`a E² - 2 b E + c = 0` with `b - a E` nonnegative (positive for nonzero
momentum).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OpticK

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix

def rootR (g : Mat 4 4) (p : V 3) : ℝ :=
  let x := tx 0 p
  let v := g⁻¹ *ᵥ x
  let a := g⁻¹ 0 0
  let b := v 0
  let c := x ⬝ᵥ v
  (b - Real.sqrt (b ^ 2 - a * c)) / a

def root [Zoom] (g : KMat 4 4) (p : KV 3) : K :=
  let x := ktx 0 p
  let v := g⁻¹ *ᵥ x
  let a := g⁻¹ 0 0
  let b := v 0
  let c := x ⬝ᵥ v
  (b - K.sqrt (b ^ 2 - a * c)) / a

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OpticK
