module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Book
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.MicroNeedle

/-!
# Equatorial slope

In slow time normalization, `aftilt` is the z motion from flat optics.
During tuning of the primary (ADS hgeo), we use its slope `slopeAt`
as a tuning condition.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Wave

variable [Request] [Design] [Book] [Block] [Loom]

def aftilt (x : Sheaf) (n : KS2) : K :=
  let f := (K.real (book.factor * target))⁻¹ • afWind x n
  f 2 - (f ⬝ᵥ n.val) * n.val 2

def slopeAt (x : Sheaf) : K :=
  difZ (fun z => aftilt x (KS2.longitude 0 z)) 0 1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo
