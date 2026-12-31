module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.Payload
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Root
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.DelayedFeedbackStatement
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Tests.Time

/-!
# Plant ports and GX probes

Payloads for the interfaces between adjacent sites in Paper IV.
`setup B` instantiates GL, given packet port B.

* KPort: regular
* JPort: singular, rate, cumulative
* Act: controls; also clamps
* Mic: sensor
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.RegularStages

open Analysis.AsymptoticField

variable [Scale] [Params] [Width]

abbrev KPort : VS := FrameRegistration.Jet
abbrev JPort : VS := FrameRegistration.Jet ×ₚ FrameRegistration.Rate ×ₚ FrameRegistration.Rate
abbrev Act : VS := VS.of (DelayedFeedback.Box (fun i => (Width.table i).u))
abbrev Mic : VS := VS.of (DelayedFeedback.Box (fun i => (Width.table i).y))

/-- Instantiates GL, given packet port `B`. -/
@[implicit_reducible] def setup [Width.Poly] (B : VS) : DelayedFeedback.Setup where
  W := Budget.width
  nx i := (Width.table i).u
  nx_poly := Width.Poly.u
  nu i := (Width.table i).u
  nu_poly := Width.Poly.u
  ny i := (Width.table i).y
  regular := KPort
  child := JPort
  packet := B

end StableCascade.RegularStages

/-!
## GX moment probes, clamp offset, write targets

Modeled payload. `extract` reads a set of local moment coordinates to
a modeled array `U`. `embed` sends them on to the (same dimension)
weighted offset coordinate `X`, used in clamps. `offset` writes the
scalar and field (in the narrow aperture). `beta` is the regular-field actuator target,
right inverse to `extract`.
-/

namespace StableCascade.Tests
open Analysis.AsymptoticField Set
open RegularStages

variable [Scale] [p : Params] [Width]

abbrev H := CCad FrameRegistration.HighJet
abbrev U := Act.X
abbrev X := Act.X

/-- Moment-probe interface. -/
class Instrument where
  extract : H →L[𝓡] U
  embed : U →L[𝓡] X
  offset : X →L[𝓡] (𝓡 × H)
  beta : U →L[𝓡] H

export Instrument (extract embed offset beta)

/-- NI, coarse prices, and exact right inverse. -/
class Priced [Instrument] : Prop where
  ni_extract : NearlyInternal extract
  ni_embed : NearlyInternal embed
  ni_offset : NearlyInternal offset
  ni_beta : NearlyInternal beta
  norm_extract : ‖extract‖ ≤ Real.exp (p.B 548)
  norm_embed : ‖embed‖ ≤ Real.exp (1.02 * Expo.visc)
  norm_offset : ‖offset‖ ≤ 1
  norm_beta : ‖beta‖ ≤ Real.exp (p.B 548)
  extract_beta (u : U) : extract (beta u) = u

export Priced (ni_extract ni_embed ni_offset ni_beta norm_extract norm_embed
  norm_offset norm_beta extract_beta)

/-!
### Writing the offset and actuator target

These are smooth histories. All assertions here concern the model.
Only `offset` uses the narrow aperture.
-/

/-- Smoothness of the written histories given unit input. -/
abbrev Satin (h : H) (A : ℝ) := SmoothTrace (p.S 203) h A

variable [Instrument]

/-- Regular actuator response: smooth, defined for all time and
cut off with room at both ends. -/
class Launch : Prop where
  support (u : U) {t : Hyper ℝ} : t ∉ Ioo 0.104 0.31 → beta u t = 0
  satin (u : U) : ‖u‖ ≤ 1 → Satin (beta u) (Real.exp (p.B 548))

/-- Ordinary offset: discounted scalar and weighted history. Also smooth;
we give this last guarantee though it's not needed downstream. -/
class Offer [Cuts] [Weight] : Prop where
  scalar (x : X) : ‖x‖ ≤ 1 → ‖(offset x).1‖ ≤ Real.exp (-0.005 * Expo.visc)
  weighted (x : X) : ‖x‖ ≤ 1 → ∀ t, G t * ‖(offset x).2 t‖ ≤ 1
  zero (x : X) {t} : φ t = 0 → (offset x).2 t = 0
  avoid (x : X) : (offset x).2 tg = 0
  satin (x : X) : ‖x‖ ≤ 1 → Satin (offset x).2 1

end StableCascade.Tests

end

end OAI.MathematicalPhysics.NavierStokes
