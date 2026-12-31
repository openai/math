module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Wing

/-!
# Spin increments

For tuning the gliders we want very fine control on the change in
`Ω` with pitch. The metric at this point is vacuum and circular,
and the Weyl and curvature formulas of the stationary reduction let
us *convert increments to area*. See ADS `tglide`, on the determinant.

The error we require here is for values, not derivatives; on use,
price holomorphy allows us to compare also derivatives.

Here we are on the block zoom.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Rotor

set_option autoImplicit false

@[expose] public section
noncomputable section

open Wing Quay ZoomCalc

variable [Request] [Design] [Block] [Ridge] [Loop]

/-- Normalized area derivative in the meridian. -/
def density (r : Roll K) (p : K) : K :=
  integralZ (boxZ 0 (2*K.pi)) (r.poseDet p) / (2*K.pi)

/-- Metric approximations in belt coordinates, to the price
needed here. -/
structure Flat (U : Set (KV 2)) (e : Sheet K) (len : K) : Prop where
  close {z} : z ∈ U → Price (s 285) (e z - keta 4)
  gradient {z} : z ∈ U → ∀ v : KV 2, Limited v →
    Price (s 285) (len⁻¹ • difZ e z v - (K.real (2/(3*√3)) * v 0) • keta 4)

/-- Increment estimate, in terms of the meridian area. -/
class Theory : Prop where
  increment {lane u b r U w} :
    Ready u (.base lane) b r U w →
    Shell.Holds (.base lane) b r →
    b.boost.Sized (.base lane) →
    Flat U ((Belt.base lane).met b.gCart) b.len →
    ∀ p q, b.Wide p → b.Wide q →
    Price (s 285)
      ((r.Ω q - r.Ω p) / b.len^2 + 2/9 * integralZ (boxZ p q) (density r))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Rotor
