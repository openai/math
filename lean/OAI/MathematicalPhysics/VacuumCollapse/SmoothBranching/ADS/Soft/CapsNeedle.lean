module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpectrum

/-!
# Needle

Terminal reading of the `+` unstable sector, for the long reversal.
The supplied dial vector includes a discount but not the final
scalar scaling. See ADS, ydegree.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft

set_option autoImplicit false

@[expose] public section

noncomputable section

open RM Ultra Years

class Needle [Dial] where
  /-- Discounted reading at an arbitrary time. -/
  dialRead [UIdx] : ℝ → Wave → Dial.V

export Needle (dialRead)

class NeedleOK [Dial] [Needle] : Prop where
  continuous : Ev (Continuous (Function.uncurry dialRead))

class Key [Dial] where
  /-- Change of variables from normalized launch parameter
  to normalized probing parameter. -/
  aimKey [UIdx] : Dial.V →L[ℝ] Dial.V

export Key (aimKey)

class KeyOK [Dial] [Key] : Prop where
  injective : Ev (Function.Injective aimKey)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft
