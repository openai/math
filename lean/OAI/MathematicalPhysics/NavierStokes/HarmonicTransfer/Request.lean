module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MatchStatement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Common

/-!
# Inputs to the two-way source solver

For the variant ending in harmonic matching, Sections A14, A16 and A17
of Paper II.

First, for the solve without kick, we take a `Request`:

* incident histories: slow ports including a slower continuation from
  the pre-emission interval;
* a perturbation to the demanded jet;
* stress coefficient.

The data are ordinary arguments. We need restricted analyticity in
these arguments; see `RigOn`.

For the cylinder solve we adjoin trial through-field data (making a
`Call`). Actual through-field feedback will be a function `Harp.tone`
of the `Request`. Then we handle also impulses. The `Prompt` assembles
the solver inputs with kick, leaving out stress (to still vary).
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

/-- Allowed size and regularity of the target jet variation. -/
def TargetFits (f : Cap.Goal) :=
  ‖f‖ ≤ Real.exp (-1e36) ∧ ∀ l, Cap.Slow .wide (f l)

/-- Solver inputs, without kick. -/
abbrev Request := Match.Slow degree × Cap.Goal × 𝓡

namespace Request

abbrev slow (r : Request) := r.1
abbrev target (r : Request) := r.2.1
abbrev stress (r : Request) := r.2.2

structure OK [Params] (r : Request) : Prop where
  slow : r.slow.OK
  target : TargetFits r.target
  stress : ‖r.stress‖ ≤ Slot.sigLoose

end Request

/-- Inputs including trial through-field. -/
abbrev Call := Request × Common

namespace Call

abbrev request (c : Call) := c.1
abbrev common (c : Call) := c.2

/-- Perturbation the cylinder should acquire via its self field. -/
def target (c : Call) : Cap.Goal := c.request.target - c.common.tell

structure OK [Params] (c : Call) : Prop where
  request : c.request.OK
  common : c.common.Valid

end Call

def requestSet [Params] : Set Request := {r | r.OK}

def callSet [Params] : Set Call := {c | c.OK}

/-! ## With kick -/

/-- Archive region solver inputs, slow and fast. -/
abbrev Prompt := (Match.Slow degree × Cap.Goal) × Match.Kick degree

namespace Prompt

abbrev slow (p : Prompt) := p.1.1
abbrev target (p : Prompt) := p.1.2
abbrev kick (p : Prompt) := p.2

abbrev trial (p : Prompt) : Match.Trial degree := (p.slow, p.kick)
abbrev request (p : Prompt) (σ : 𝓡) : Request := (p.slow, p.target, σ)

/-- Kick cleared, for studying the baseline solution. -/
abbrev idle (p : Prompt) : Prompt := (p.1, 0)

variable [Params]

structure OK (p : Prompt) : Prop where
  slow : p.slow.OK
  target : TargetFits p.target
  kick : p.kick.OK

theorem OK.trial {p : Prompt} (h : p.OK) : p.trial.OK :=
  ⟨h.slow, h.kick⟩

theorem OK.request {p : Prompt} (h : p.OK) {σ : 𝓡} (hσ : ‖σ‖ ≤ Slot.sigLoose) :
    (p.request σ).OK :=
  ⟨h.slow, h.target, hσ⟩

theorem OK.idle {p : Prompt} (h : p.OK) : p.idle.OK :=
  ⟨h.slow, h.target, Match.Kick.ok_zero⟩

end Prompt

def promptSet [Params] : Set Prompt := {p | p.OK}

end ThroughLayer

namespace FastPack
open ThroughLayer

-- Named variants of the `fast_pair` caches (multiple Request spaces).
@[reducible] scoped instance (priority := high) throughRequestGroup :
    NormedAddCommGroup Request := inferInstance
@[reducible] scoped instance (priority := high) throughRequestSpace :
    @NormedSpace 𝓡 Request _ NormedAddCommGroup.toSeminormedAddCommGroup := inferInstance

fast_pair 𝓡 Call
fast_pair 𝓡 Prompt

end FastPack

/-! ## Through-field solution -/

namespace ThroughLayer
open scoped FastPack

/-- Through-field chosen in the last step of the source solver. -/
class Harp where
  tone : Request → Common

variable [Harp]

abbrev Harp.call (r : Request) : Call := (r, tone r)

variable [Params]

class HarpOK : Prop where
  valid : ∀ r ∈ requestSet, (Harp.tone r).Valid
  rig : RigOn Harp.tone requestSet

variable [HarpOK]

theorem Request.OK.call {r : Request} (h : r.OK) : (Harp.call r).OK :=
  ⟨h, HarpOK.valid _ h⟩

theorem Harp.maps_call : Set.MapsTo call requestSet callSet :=
  fun _ h => Request.OK.call h

theorem Harp.rig_call : RigOn call requestSet :=
  RigOn.id.prodMk HarpOK.rig

end HarmonicTransfer.ThroughLayer

end

end OAI.MathematicalPhysics.NavierStokes
