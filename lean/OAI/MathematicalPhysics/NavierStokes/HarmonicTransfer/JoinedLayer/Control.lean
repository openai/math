module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.IntroTransferNominal
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MatchStatement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot.AssemblyCoordinates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChamberSolution.Hours
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HyperfiniteJoining.Scope
public import OAI.Analysis.Harmonic.SolidHarmonic.VJet.NearlyInternalJet


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.JoinedLayer

open Analysis.AsymptoticField Set
open scoped BoundedContinuousFunction Pointwise FastCol FastVJet

variable [Scale] [Params]

/-! ## Proxy exterior field

This dial stands for the exterior velocity field, in slot units:
* combining base and first variation,
* multiplied by startup cutoff,
* through a little past `Slot.flip` (the cut).

Uses:
* singular-port projection;
* return geometry at trial dials;
* diagnosis of the wind for the CW rule.

Topologically, these and the other dials are based on bounded continuous
functions; the good sets for contraction (`IsBox`) do the work of remembering
nearly-internal field conditions.
-/

/-- Through the cut (little collar into the next piece). -/
abbrev early : Set 𝓡 := ChamberSolution.before Slot.flip

/-- Where the proxy field should agree with actual data. -/
def arena : Set (𝓡 × AsymptoticVector3) := early ×ˢ {x | 1 < ‖x‖}

/-- Exterior field dial. -/
abbrev Proxy := (𝓡 × AsymptoticVector3) →ᵇ AsymptoticVector3

/-- Same mixed space-time jet test as in `HyperfiniteJoining.Exterior`. -/
abbrev proxyDirections (x : AsymptoticVector3) : Set (𝓡 × AsymptoticVector3) :=
  Metric.closedBall 0 HyperfiniteJoining.sight ×ˢ Metric.closedBall 0 ‖x‖

/-- Constraints for the dial: small with slow variation, solenoidal.
The zero extension is not assumed nearly internal. -/
structure Proxy.Valid (f : Proxy) (amp : ℝ) : Prop where
  outside : ∀ q ∉ arena, f q = 0
  initial : ∀ t ≤ 0, ∀ x, f (t, x) = 0
  reg : RegularOn f arena
  jet : ∀ q ∈ arena, JetBound (proxyDirections q.2) f q amp
  div : ∀ q ∈ arena, cdiv univ (fun x => f (q.1, x)) q.2 = 0

abbrev Proxy.Good (f : Proxy) := f.Valid (pe (-100))

/-- Proxy expressed in side units. -/
def Proxy.wind (f : Proxy) : TwoRegionControl.Wind :=
  fun t x => TwoRegionControl.rSide⁻¹ • f (t, TwoRegionControl.ofSide x)

/-! ## Controls and their boxes -/

/-- Packing trims and proxy exterior field. -/
abbrev Shell := Tip.Ctrl × Proxy

def shellBox : Set Shell := {u | u.Good} ×ˢ {f | f.Good}

variable [Capacity]

/-- The *variation* of the early program, on top of the response at
zero wind and actuator. Using this as feedback dial rather than the
actuator itself allows us to handle even nonanalytic rules. -/
abbrev Knob := Match.Port degree

abbrev knobRate : 𝓡 → ℝ := fun _ => TwoRegionControl.e 140

def knobBox : Set Knob :=
  {k | Match.Allowed k univ TwoRegionControl.tEnter knobRate Program.tolerance} ∩
  {k | ∀ t, TwoRegionControl.tBack ≤ t → k t = 0}

/-- Variables outside the Match solver; determine the program. -/
abbrev Control := Shell × Knob

def controlBox : Set Control := shellBox ×ˢ knobBox

abbrev Control.trim (c : Control) := c.1.1
abbrev Control.proxy (c : Control) := c.1.2
abbrev Control.knob (c : Control) := c.2
abbrev Control.wind (c : Control) := c.proxy.wind

/-- Rule command at zero diagnoses. -/
def atZero [Transfer.Commission] : Program.Wave degree :=
  Transfer.Commission.rule.respond (Control.wind 0) 0

/-- Early command used in a trial. -/
def Control.lead [Transfer.Commission] (c : Control) : Program.Wave degree :=
  atZero + ⇑c.knob

/-- All controls and ports to solve for. -/
abbrev Both := Control × Match.Trial degree

-- Optional cache for RigOn and Disc (reducible aliases).
namespace FastControl
omit [Params]

fast_instances Control [NormedAddCommGroup]
@[reducible] scoped instance (priority := high) :
    @NormedSpace 𝓡 Control _ NormedAddCommGroup.toSeminormedAddCommGroup := inferInstance

fast_instances Both [NormedAddCommGroup]
@[reducible] scoped instance (priority := high) :
    @NormedSpace 𝓡 Both _ NormedAddCommGroup.toSeminormedAddCommGroup := inferInstance

end FastControl

open scoped FastControl

/-- Narrowing factor used as the strict gain for the second dial. -/
abbrev trimDown : 𝓡 := ps (-90)
def smallerBox := trimDown • controlBox

/-- Validity of the wide and narrow boxes used for feedback. -/
class Boxes : Prop where
  shell : IsBox shellBox
  control : IsBox controlBox
  small : IsBox smallerBox
  sub : smallerBox ⊆ controlBox
  strict : ‖trimDown‖ < 1
  breeze (c : Control) (hc : c ∈ controlBox) : TwoRegionControl.Breeze c.wind

/-! ## Whole feedback -/

def bothSet : Set Both := controlBox ×ˢ {m | m.OK}

/-- Port solution, as function of controls. -/
class Inner where
  ports : Control → Match.Trial degree

abbrev Inner.pair [Inner] (c : Control) : Both := (c, ports c)

/-- The port solution stays in bounds and depends analytically on controls. -/
class InnerLaw [Inner] : Prop where
  valid : MapsTo Inner.pair controlBox bothSet
  rig : RigOn Inner.pair controlBox

/-- Feedback from return geometry to the actuator for the CW rule.
Used after `Inner` but before `Final`. -/
class Responder where
  reply : Control → TwoRegionControl.Anchor

/-- Actuator values are especially tiny, with analytic dependence. -/
class ResponseLaw [Responder] : Prop where
  valid : MapsTo Responder.reply controlBox (TwoRegionControl.anchorGain • TwoRegionControl.anchorBox)
  rig : RigOn Responder.reply controlBox

/-- Control setting solving for the last dials. -/
class Final where
  control : Control

/-- Choice of all dials for producing the matched layer. -/
abbrev Final.pair [Final] [Inner] := Inner.pair control

/-- Actuator value for the matched layer. -/
abbrev Final.anchor [Final] [Responder] := Responder.reply control

end HarmonicTransfer.JoinedLayer

end

end OAI.MathematicalPhysics.NavierStokes
