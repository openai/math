module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Room
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Wick

/-!
# Declaring the gates

Leading pair of apertures: the Q slots, providing control of the
stressed equation in the regularized construction.
Remaining apertures: the pressure-writing construction.

Assemble the gates once, before any solver runs. This file handles
their elementary laws. It is not concerned with aperture coverage
or the particular pattern declared within any ribbon.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.FinalInsertion

open Analysis.AsymptoticField Set NonlinearStack
open Real (exp)
open scoped FastCol

variable [Scale] [p : Params]

class RibbonQ where
  band : Gate

class RibbonK where
  band : Gate

variable [Room] [Stage] [RibbonQ] [RibbonK]

/-- Elementary requirements at the pair of control apertures. -/
class HungQ : Prop where
  laws (i) : i < 2 → Wick.Laws (banner Stage.reed RibbonQ.band) i

/-- Requirements at the writing apertures (including probe gate). -/
class HungK : Prop where
  laws (i) : 2 ≤ i → Wick.Laws (banner Stage.reed RibbonK.band) i

/-- Upon installation of gates. -/
class BandLaw [Gates] : Prop where
  q (dark i) : i < 2 → (flag dark).gate i = RibbonQ.band i
  k (i) : 2 ≤ i → (flag false).gate i = RibbonK.band i
  gates (dark) : (flag dark).Gates

end PressureFeedback.FinalInsertion

end

end OAI.MathematicalPhysics.NavierStokes
