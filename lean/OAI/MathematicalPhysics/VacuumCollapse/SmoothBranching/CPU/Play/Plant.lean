module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Annual
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationScope
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CalParamTurf

/-!
# Nominal playback data

At an annual ticket we use the played solution, hence also its tape for
the nominal field and its slot rates (including the rates coming from the
geometry). This small contract identifies these pieces of the servo's
playback data; in particular the nominal waveform is the actual page, not
its stored primitive.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Play

set_option autoImplicit false

@[expose] public section

noncomputable section

open Low Ultra Param Stab

class Plant [Bench] [Scope] [Stock] [Annual] [Playback] : Prop where
  rates : Ev (Low.rates = fun z => Scope.rates (ticket z))
  film : Ev (Low.film = fun z => Weyl.Dv turf.L (Scope.tape (ticket z)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Play
