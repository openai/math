module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.ReduceAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric

/-!
# Einstein wave reduction: interface

`Reduction` collects local (purely differential) identities of Ha2.1 needed for
ordinary finite-time evolution and vacuum constraint propagation.

* `ricci_eq`: reconstruct Ricci in terms of the gauge and the reduced equation residual.
* `box_C`: second-order propagation identity for the gauge. In particular, on a region
  where the reduced equation holds, the gauge satisfies a linear homogeneous wave system.

All the identities apply to fields which need not be solutions. This is also useful when
linearizing for wave packet arguments. For regularity of the operators, see
`SmoothBranching.PDE.Ein.ReduceSmooth`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein

set_option autoImplicit false

public section

open Matrix
open scoped Matrix.Norms.Elementwise

local notation "Vec" => V 4
local notation "M" => Mat 4 4

class Reduction : Prop where
  ricci_eq {S : Vec → Settings} {g : Vec → M} {x : Vec}
      (hS : ContDiffAt ℝ 1 S x) (hg : Coord.IsMetricAt 2 g x) :
    Coord.ricci g x = ricExpr (S x) (g x) (C S g x) (grad (C S g) x) (F S g x)
  box_C {S : Vec → Settings} {g : Vec → M} {x : Vec}
      (hS : ContDiffAt ℝ 2 S x) (hg : Coord.IsMetricAt 3 g x) :
    wavePrincipal (g x)⁻¹ (C S g) x =
      Q (S x) (grad S x) (g x) (grad g x)
        ((C S g x, grad (C S g) x), (F S g x, grad (F S g) x))

/-! ### Conventions and harmonic-gauge identity (no contract needed) -/

theorem gamma_eq (g : Vec → M) (x : Vec) :
    gamma (g x) (grad g x) =
      fun a => .of fun i j => Coord.christ g x a i j := by
  ext a i j
  rw [gamma, of_apply, of_apply, Coord.christ, ← Finset.sum_div, div_eq_mul_inv, mul_comm]
  rfl

theorem gaugePrincipal_eq {g : Vec → M} {x : Vec} (hs : (g x).IsSymm)
    (hd : (g x).det ≠ 0) :
    gaugePrincipal (g x) (grad g x) = g x *ᵥ
      contractGamma (g x) (fun a => .of fun i j => Coord.christ g x a i j) := by
  rw [← gamma_eq]
  exact gaugePrincipal_mulVec hs hd _

theorem ricci_conn (g : Vec → M) (x : Vec) :
    Coord.ricci g x = connectionRic (gamma (g x) (grad g x))
      (grad (fun y => gamma (g y) (grad g y)) x) := by
  simp only [gamma_eq]
  rfl

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein
