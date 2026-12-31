module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerBasic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HyperfiniteJoining.Scope
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Late
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot.AssemblyCoordinates

/-!
# Joined layer

All stages compiled into a single family in physical (slot)
coordinates. It's here that we'll read not just the base motion
but an actual first variation.

This low-level API doesn't know where this layer came from.
See `Origins` for how the solution restricts to the stages,
and `Record` for the passage to the theorem's event data.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.JoinedLayer

open Analysis.AsymptoticField Set

variable [Scale]

/-- The assembled layer, with launch time, incident velocity,
and stress schedule (before multiplying by the stress parameter). -/
class Page where
  launch : 𝓡
  layer : Vortex
  v : 𝓡 → AsymptoticVector3 → AsymptoticVector3
  gamma : 𝓡 → 𝓡

variable [Params] [Page]

/-- Through a little before launch and after slot end. -/
def Page.day : Set 𝓡 :=
  Slot.collar ∩ {s | Page.launch ≤ s ∨ ‖s - Page.launch‖ < Slot.tiny}

/-- Slot time × stress. -/
abbrev Page.domain := HyperfiniteJoining.scope Page.day
abbrev Page.incident (p : 𝓡 × 𝓡) := Page.v p.1
abbrev Page.weight (p : 𝓡 × 𝓡) := p.2 * Page.gamma p.1

/-- Exact evolution, including the stress force. -/
class Evolving : Prop where
  evolving : Page.layer.Evolving Page.domain Page.incident Page.weight
  amplitude (s) : ‖Page.gamma s‖ ≤ 1

/-- The evolution and also the frame property at zero stress. -/
class Historic : Prop where
  historic : Page.layer.Historic Page.domain Page.incident Page.weight

/-- Clearance and confinement of the whole family, not just the base. -/
class Contained : Prop where
  contains : ∀ p ∈ Page.domain, ∀ x, Page.layer p x ≠ 0 → Slot.clearance p.1 x

end HarmonicTransfer.JoinedLayer

end

end OAI.MathematicalPhysics.NavierStokes
