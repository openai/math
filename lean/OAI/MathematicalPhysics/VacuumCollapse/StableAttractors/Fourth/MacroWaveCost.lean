module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Coupler.MacroTwin
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRaySymbol
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotFine
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroClimate

-- internal

/-!
# Rough wave coefficients at chosen cap

Small port for a scaling estimate from `Climate`. If actual solution
and auxiliary data are controlled with derivative cost d and
order-zero bounds, the wave operator's coefficients have analogous
control, with base loss 2d. No soft-host estimates needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth

set_option autoImplicit false

open ER
open Ep (K)

public theorem wave_sym [Epoch] (R : Region) (k : Shape) {d : ℝ} {x : ℋ (X 4)} (hd : 0 ≤ d)
    (hg : K.Sym d 0 R.actual x) (ha : K.Sym d 0 R.aux x)
    (ag : K.g.Adm (tensor R.actual x)) :
    K.Sym d (2*d) (k.wave R.frozen R.actual) x := /-impl-/
  Climate.wave_sym R k hd hg ha ag

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth
