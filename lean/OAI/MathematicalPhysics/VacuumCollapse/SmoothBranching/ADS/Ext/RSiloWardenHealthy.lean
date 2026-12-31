module

public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseComplex

/-!
# Low coercivity criteria for compact metrics

We work in the compact spacetime coordinates, time first. Conditions here
are pointwise over the price field `K`; analytic regularity of families is
separate. Alongside a price-level criterion (`Healthy`) we use a quantitative
version (`Wholesome`) to track secular drift even in late steps where the
fixed compact parameters can have finite size.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

variable [Zoom]

open scoped Matrix
local notation "M" => Matrix (Fin 4) (Fin 4) K

/-- Inverse metric quadratic form. -/
def quadForm (g : M) (p : Fin 4 → K) : K :=
  p ⬝ᵥ (g⁻¹ *ᵥ p)

/-- Lorentzian, computational time timelike (both frame and coframe);
coercivity at price 0. -/
structure Healthy (g : M) : Prop where
  symm : g.IsSymm
  price : Price 0 g
  inv_price : Price 0 g⁻¹
  det_neg : g.det < 0
  det_low : Low 0 g.det
  time_neg : g⁻¹ 0 0 < 0
  time_low : Low 0 (g⁻¹ 0 0)
  spatial_pos (p : Fin 3 → K) (hp : p ≠ 0) : 0 < quadForm g (Fin.cons 0 p)
  spatial_low (p : Fin 3 → K) (hp : Low 0 p) : Low 0 (quadForm g (Fin.cons 0 p))

/-- Uniform criterion, used with a positive constant `c`. -/
structure Wholesome (c : K) (g : M) : Prop where
  symm : g.IsSymm
  size : ∀ i j, |g i j| ≤ c⁻¹
  inv_size : ∀ i j, |g⁻¹ i j| ≤ c⁻¹
  det : g.det ≤ -c
  time : g⁻¹ 0 0 ≤ -c
  spatial (p : Fin 3 → K) : c * (p ⬝ᵥ p) ≤ quadForm g (Fin.cons 0 p)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
