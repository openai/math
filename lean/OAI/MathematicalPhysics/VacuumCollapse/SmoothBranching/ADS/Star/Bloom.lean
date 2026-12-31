module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Kit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Tip.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldSignalStrip

/-!
# Singular core: certificates for its behavior

Besides the geometric preparation of the singular insertion,
we need the behavior at the tip to carry over.
`Bloom` is for producing emitters (with their approach and visibility)
and other causal conclusions. `Performs` is for the recording
assertions. The former we can build into our notion of a good core;
the latter refers to extra parameters common throughout an offer.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star

set_option autoImplicit false

@[expose] public section

noncomputable section

def Core.profile (c : Core) : Emitter.Profile :=
  ⟨World.disk, c.T, c.x, c.decay⟩

structure Bloom (c : Core) : Prop where
  engine : Emitter.EngineI c.profile c.gi true
  tip : Tip.Engine c.gi
  chatter : World.Chatter c.gi c.ge c.T c.x c.h.toRadGraph

class CoreBloom [CoreKit] : Prop where
  bloom {r : ℕ} {c : Core} (h : good r c) : Bloom c

def Performs (f : Firmware) (s : Script) (w : Obs.Dials) (c : Core) : Prop :=
  Obs.Kit f s w c.T c.x c.decay c.gi c.ge c.h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star
