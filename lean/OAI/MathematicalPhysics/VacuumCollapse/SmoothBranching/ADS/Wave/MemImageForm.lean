module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PaletteAngle

/-!
# Body portraits

Observables of ordinary cells in the reflecting argument; see the radiation
moments used in ADS `hcell`. In body coordinates centered
on a ruling ring, normalize as for `Angle.band`. In particular use contravariant
current components in the longitude and the **normalized** vertical coordinate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix

namespace Angle

variable [Zoom]

/-- Longitude current in band coordinates. -/
def bandU (J : KS2 → Fin 3 → K) (ell y φ : K) : K :=
  ell/2 * (arr3 (-K.sin φ) (K.cos φ) 0 ⬝ᵥ J (KS2.longitude φ (ell*y)))
    / K.sqrt (1 - (ell*y)^2)

/-- Vertical current in band coordinates. -/
def bandL (J : KS2 → Fin 3 → K) (ell y φ : K) : K :=
  J (KS2.longitude φ (ell*y)) 2 / 2

end Angle

namespace Mem.Stem

variable [Request] [Design] [Block] [Loom] (s : Stem)

def bodyρ : KS2 → K :=
  s.bodyRead s.ρ

def bodyImpact (n : KS2) : Fin 3 → K :=
  (KS3.rotate s.can.frm)ᵀ *ᵥ s.impact (KS2.rotate s.can.frm n)

def bandQ (ell : K) : K → K → K := Angle.band s.bodyρ ell

def bandU (ell : K) : K → K → K := Angle.bandU s.bodyImpact ell

def bandL (ell : K) : K → K → K := Angle.bandL s.bodyImpact ell

end Mem.Stem

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
