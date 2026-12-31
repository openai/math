module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Request
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Attested

/-!
# Arguments when a grating is given

For the quiet, long and focusing steps of the two-way source solver, as
used in Paper II A14, A16 and A17. We postpone choosing gratings until
solving for emission. The `Note` arguments thus include a trial grating.

Touches-narrow is not required of the trial grating. It is required of
the final choice, for pedestal positivity.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer
open Analysis.AsymptoticField

variable [Scale] [Capacity]

namespace ThroughLayer
open scoped FastPack

abbrev Note := Call × Skt

namespace Note
abbrev call (n : Note) := n.1
abbrev gr (n : Note) := n.2

abbrev slow (n : Note) := n.call.request.slow
abbrev stress (n : Note) := n.call.request.stress
abbrev common (n : Note) := n.call.common

structure OK [Params] (n : Note) : Prop where
  call : n.call.OK
  gr : Attested .wide n.gr

end Note

def noteSet [Params] : Set Note := {n | n.OK}

/-- Choosing the grating. -/
class Tune where
  gr : Call → Skt

abbrev Tune.note [Tune] (c : Call) : Note := (c, gr c)

abbrev Harp.note [Tune] [Harp] (r : Request) := Tune.note (call r)

end ThroughLayer

namespace FastPack
fast_pair 𝓡 ThroughLayer.Note
end FastPack

namespace ThroughLayer
open scoped FastPack

variable [Params] [Tune]

class TuneOK : Prop where
  maps : Set.MapsTo Tune.note callSet noteSet
  near : ∀ c ∈ callSet, TouchesNarrow (Tune.gr c)
  rig : RigOn Tune.note callSet

variable [TuneOK]

theorem Call.OK.note {c : Call} (h : c.OK) : (Tune.note c).OK := TuneOK.maps h
theorem Call.OK.near {c : Call} (h : c.OK) : TouchesNarrow (Tune.gr c) := TuneOK.near _ h

variable [Harp] [HarpOK]

theorem Request.OK.note {r : Request} (h : r.OK) : (Harp.note r).OK := h.call.note
theorem Request.OK.near {r : Request} (h : r.OK) : TouchesNarrow (Harp.note r).gr := h.call.near

theorem Harp.maps_note : Set.MapsTo note requestSet noteSet := TuneOK.maps.comp maps_call

theorem Harp.rig_note : RigOn note requestSet := TuneOK.rig.comp rig_call maps_call

end ThroughLayer
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
