module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Slope.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.API

/-!
# Concordance of slope null rays with bicharacteristics

In sliced coordinates for a regular Lorentz metric we identify the direction
spheres (null slopes ↔ unit spatial momenta) and their ray flows.
`theta`, the affine derivative ratio, reads out as a frequency ratio.

This is used e.g. in transport of calibrated station tests to the slope
formulation (parts of Ih, Za4), and for the creasing stationary hypotheses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section
open Set Filter
open scoped ContDiff Matrix Matrix.Norms.Elementwise

section
namespace Bichar

def toSlope (g : Met) (s : ℝ) (e : Phase) : Slope.Z :=
  (e.1, vel (g (tx s e.1)) e.2)

def ofSlope (g : Met) (s : ℝ) (z : Slope.Z) : Phase :=
  normed (z.1, -sp (g (Slope.pos s z) *ᵥ Slope.vec z))

class Concord : Prop where
  toSlope_diff {g s} {e : Phase} (h : Regular g (tx s e.1)) (hp : e.2 ≠ 0) :
    DifferentiableAt ℝ (toSlope g s) e
  ofSlope_diff {g s z} (h : Regular g (Slope.pos s z)) (hz : Slope.b g s z = 0) :
    DifferentiableAt ℝ (ofSlope g s) z
  b_toSlope {g s} {e : Phase} (h : Regular g (tx s e.1)) (hp : e.2 ≠ 0) :
    Slope.b g s (toSlope g s e) = 0
  rad_ofSlope {g s z} (h : Regular g (Slope.pos s z)) (hz : Slope.b g s z = 0) :
    rad (ofSlope g s z).2 = 1
  ofSlope_toSlope {g s} {e : Phase} (h : Regular g (tx s e.1)) (hp : e.2 ≠ 0) :
    ofSlope g s (toSlope g s e) = normed e
  toSlope_ofSlope {g s z} (h : Regular g (Slope.pos s z)) (hz : Slope.b g s z = 0) :
    toSlope g s (ofSlope g s z) = z
  lives_toSlope {g s e t} (h : Lives g s e t) : Slope.Lives g s (toSlope g s e) t
  flow_toSlope {g s e t} (h : Lives g s e t) :
    Slope.flow g s (toSlope g s e) t = toSlope g t (ray g s e t)
  theta_toSlope {g s e t} (h : Lives g s e t) :
    Slope.theta g s (toSlope g s e) t =
      aff (g (tx s e.1)) e.2 / aff (g (tx t (ray g s e t).1)) (ray g s e t).2
  lives_ofSlope {g s z t} (h : Slope.Lives g s z t) (hz : Slope.b g s z = 0)
      (hg : ∀ u ∈ uIcc s t, Regular g (Slope.pos u (Slope.flow g s z u))) :
    Lives g s (ofSlope g s z) t

namespace Regular
export Concord (toSlope_diff ofSlope_diff b_toSlope rad_ofSlope ofSlope_toSlope toSlope_ofSlope)
end Regular
namespace Lives
export Concord (lives_toSlope flow_toSlope theta_toSlope)
end Lives
end Bichar
end

namespace Slope.Lives
export Bichar.Concord (lives_ofSlope)
end Slope.Lives

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
