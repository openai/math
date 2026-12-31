module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastRootRun
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIVDefs

/-!
# The scalar potentials and soft forcing

Compare ADS (xray), summation and the principal action. In estimates
for the critical gradient we use two outputs of ray-diagonal
calculations.

* A scalar potential (in the ray-budget formalism). Physically this
  is a phase shift for high waves. It comes from blocks cubic in the
  state (one low leg), quartic (one filled high pair), and from the
  source.
* Soft forcing `softForm`, tested in any direction. It's the other
  reading of the cubic blocks: the two high slots are filled and we
  test in the low one.

This file gives the data interface.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra RM Years Front

class Potentials [Request] [Design] [Scene] where
  linearVeil [UIdx] [Horizon] : RunField → Veil
  pairVeil [UIdx] [Horizon] : WaveField → WaveField → Veil
  forceVeil [UIdx] [Horizon] : RawField → Veil
  softForm [UIdx] [Horizon] : RunField → WaveField → WaveField → ℂ

export Potentials (linearVeil pairVeil forceVeil softForm)

variable [Request] [Design] [Scene] [Potentials] [UIdx]

/-- All three contributions to the scalar potential. -/
def potential [Horizon] (F : RawField) (x : RunField) : Veil :=
  linearVeil x ++ pairVeil (wavePart x) (wavePart x) ++ forceVeil F

def potentialAt (t : ℝ) (F : RawField) (x : RunField) : Veil :=
  letI : Horizon := ⟨t⟩
  potential F x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null
