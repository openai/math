module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.WBaseDetuneFreeArc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIWallDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIQuarticDefs

/-!
# Cubic response

Obstruction for a regular detuned family, in paired form. The constant
multiplying the wall pairing normalizes it as the resonant quartic plus
the correction from detuning. In `fee`, the infinitesimal detuning
operator on the real wall trace of the free wave specifies `z` by its
own real wall trace; `y` is a test wave.

This calculation is for the *regular* disk, before introducing any hole.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open Wave Wave.Lab Pack

class DoseTheory [OptNorm] [SecNorm] [Request] [Design] [Block] [Loom] : Prop where
  drive_two {p σ x g} :
    FreeArc p σ x g → driveCoef 2 σ g = 0
  fee {p σ x g} :
    FreeArc p σ x g → ∀ {θ y z}, Pos y → Pos z →
    (let w := fun φ => Grav.kWallReal (x φ)
     Grav.kWallReal z = ((-σ.d0) • wTime w + wAxle σ.Ω w + dPhase σ.ν w) θ) →
    KC.ofK ((-K.real qDrive) / (2 * K.real qOpt)) *
      wwip (Grav.kWall y) (fun a => (driveCoef 3 σ g θ a).map KC.ofK) =
    B (x θ) (x θ) y (x θ) + KC.I * kip2 y z

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward
