module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Loom

/-!
# Angular rate steering target

Reflecting construction (see ADS, chapter I, astroid steering).
We choose a small change to the radial energy rate, aiming to
prevent high-order degeneracy of the astroid shear. Up to an
irrelevant constant, we prescribe this change as `amp` times
`poly` of the latitude.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave

variable [Request] [Design] [Block]

/-- The seven coefficients (even powers 2 to 14). -/
class Stencil where
  b : Fin 7 → K
  bound (i) : |b i| ≤ 1

def Stencil.poly [Stencil] (z : K) : K :=
  ∑ i, Stencil.b i * z ^ (2 * (i.val + 1))

def Stencil.amp [Loom] : K :=
  mon (Bb + Ar) / Loom.N

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo
