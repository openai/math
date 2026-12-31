module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Labels
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ResponseInvarianceStatement
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RegularStages.Definition
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Space
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.SmoothPayloads
public import OAI.Analysis.AsymptoticField.Expo.ExponentPriorities


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.CapsuleExposure

open ResponseSwitch (Phase)
open Analysis.AsymptoticField RegularStages

variable [Scale] [p : Params] [Width]

/-- The cradle on leaving Minus, passing or entering Main, issuing,
or arriving at Minus. -/
inductive Dock
  | send | pass | issue | accept
deriving DecidableEq

/-- Shield width, in cell units. -/
abbrev tripWidth := scalePower (p.S 146)

def Dock.power : Dock → ℝ
  | .send => 0.26
  | .pass => 0.27
  | .issue => 0.30
  | .accept => 0.35

abbrev radius (d : Dock) (i : ℕ) := tripWidth i ^ d.power
abbrev capsule (d : Dock) (i : ℕ) := Pkt 1000000 (radius d i)

/-- The index of a cell of cargo in crew `k`, at any dock. -/
abbrev Idx (k : Crew) (i : ℕ) := (Width.table i).cell k

/-- Scalar quantities, one per cell. -/
abbrev Qty (k : Crew) : VS := VS.of (ColArray (Idx k) fun _ => ℝ)

/-- Batch of packets, one per cell. -/
abbrev Batch (d : Dock) (k : Crew) : VS := VS.of (ColArray (Idx k) (capsule d))

/-- Environment velocity. -/
abbrev Bell : VS := VS.of (DCol fun i => SmTime 1000000 (scalePower (p.S 218) i))

/-- Field report or storage proxy. -/
abbrev Fax : VS := VS.of (DCol fun i => SmTime 1000200 (scalePower (p.S 218) i))

/-- Weather in Minus: velocity and visibility factor. -/
abbrev Fog := Bell ×ₚ VS.r

/-- Weather in Main: velocity and two viscosity factors. -/
abbrev Sky := Bell ×ₚ VS.r ×ₚ VS.r

abbrev Weather : Phase → VS
  | .late => Fog
  | .early => Sky

abbrev landing : Phase → Dock
  | .late => .accept
  | .early => .pass

/-- Private bank setting. -/
abbrev Setting (a : Phase) := ResponseSwitch.Settings a Width.panel

/-- Public writing bits. The "plus" component is ignored; the bit used for
it is always true. -/
abbrev Data := Ultra fun i => Idx .data i → Bool

abbrev rawSigns : Crew → RepresentativeSequence Type
  | .bank a => fun i => (Width.panel i).Setting a
  | .data => fun i => Idx .data i → Bool
  | _ => fun _ => Unit

/-- Signs: bank settings, public writing bits or dummy. -/
abbrev Signs (k : Crew) := Ultra (rawSigns k)

def rawBit (i : ℕ) : (k : Crew) → rawSigns k i → Idx k i → Bool
  | .bank _, s, x => x.1.bit s x.2
  | .data, _, .inl _ => true
  | .data, s, .inr x => s (.inr x)
  | .mic, _, _ | .queue, _, _ | .sign, _, _ | .analog, _, _ | .seed, _, _ => true

/-- Default signs. For dummy pilot arguments and, e.g., diagnostic tests. -/
def blank (k : Crew) : Signs k :=
  Ultra.mk fun _ =>
    match k with
    | .bank _ => fun _ _ => true
    | .data => fun _ => true
    | .mic | .queue | .sign | .seed | .analog => ()

/-- Tags expected on the arriving digital crews. -/
abbrev Tags : Phase → Type
  | .late => Setting .late × Setting .early × Data
  | .early => Setting .early × Data

/-- Digital cargo for ignition. -/
abbrev Cup : Phase → VS
  | .late => Qty (.bank .late) ×ₚ Qty (.bank .early) ×ₚ Qty .data
  | .early => Qty (.bank .early) ×ₚ Qty .data

abbrev Badge (a : Phase) : VS :=
  VS.of (ResponseSwitch.Table a Width.panel) ×ₚ VS.of (ResponseSwitch.Target a Width.panel)

abbrev Dial (a : Phase) : VS :=
  VS.of (ResponseSwitch.Lit a Width.panel) ×ₚ VS.of (ResponseSwitch.Knob a Width.panel)

/-- Public console: menu badge; in Minus also receiver and actuator gains. -/
abbrev Tray : Phase → VS
  | .late => Badge .late ×ₚ Qty .mic ×ₚ Qty .analog
  | .early => Badge .early

class Gates where
  /-- Entrance emission at the given active arrival (spent emitter or seed). -/
  enter (a : Phase) :
    Weather a ×ₚ Batch (landing a) (Crew.busy a) ⇝ Fax
  /-- Digital survey, takes entrance proxy. -/
  survey (a : Phase) (k : Crew) :
    Weather a ×ₚ Fax ×ₚ Batch (landing a) k ⇝ Qty k
  /-- Flash emission (restoration and script) given digital cargo.
  Eligibility can depend on the settings. -/
  flash (a : Phase) (s : Tags a) : Weather a ×ₚ Cup a ⇝ Fax
  /-- Console tray, takes flash proxy. -/
  tray (a : Phase) : Weather a ×ₚ Fax ⇝ Tray a
  /-- Literals at given setting, takes flash proxy. -/
  dial (a : Phase) (s : Setting a) : Weather a ×ₚ Fax ⇝ Dial a
  /-- Incoming analog signal, takes entrance and flash proxies.
  Also for pilots and calibrations. -/
  read (a : Phase) (k : Crew) :
    Weather a ×ₚ Fax ×ₚ Fax ×ₚ Batch (landing a) k ⇝ Qty k
  /-- Minus exit emission, and signed packet departure. -/
  expose : Fog ×ₚ Qty .sign ⇝ Fax ×ₚ Batch .send .sign
  /-- Mint departure packets in Minus, all crews going to given destination
  except sign. Takes Minus flash and exit proxies.
  In particular, private book copies at given setting. -/
  mint (dest : Phase) (k : Crew) (tag : Signs k) :
    Fog ×ₚ Fax ×ₚ Fax ⇝ Batch .send k
  /-- Restored writing payload for the Main continuation.
  Takes Main flash proxy. -/
  wand (s : Data) : Sky ×ₚ Fax ⇝ Qty .data

end StableCascade.CapsuleExposure

namespace StableCascade.ControllerOperation

open CapsuleExposure

/-- Private settings chosen for the two phases. -/
class Seeds [Width] where
  late : Setting .late
  early : Setting .early

end StableCascade.ControllerOperation

end

end OAI.MathematicalPhysics.NavierStokes
