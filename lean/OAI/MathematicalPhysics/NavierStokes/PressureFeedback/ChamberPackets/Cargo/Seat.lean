module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Berth
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Cargo.FramesForCargoTransport
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Lens
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Toll.Read
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Relay.Vessel
public import OAI.Analysis.AsymptoticField.VectorRepresentatives

/-!
# Seating charts

Interface for passing from real data to a cargo forecast.

* `Seats` says the Col placements model both views of the solver's labels.
* `Bonus` is the pair of rough response bounds used for coercivity.
* `Granted` are additional conditions on individual unit calls.
* `Pilots` collects the outgoing assertions: coercivity and the forecasts.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets.Cargo

open Analysis.AsymptoticField Set Filter
open Relay hiding Ang probe
open scoped FastCol Matrix Matrix.Norms.Elementwise FastVector

variable [param : Params] [Scale]

abbrev Cameras := ∀ i, Camera (bills i)

def Within (f : RepresentativeSequence Staff) (T : RepresentativeSequence ℝ) (t : 𝓡) : Prop :=
  Represents T t ∧ (Ev i, T i ∈ (f i).period)

/-- Seat correspondence for one placement.
The raw angle coordinate is an offset; Col data
are envelopes, with the section using phase plus offset. -/
def Mimics (s : Scene) (f : RepresentativeSequence Staff)
    (v : RepresentativeSequence StaffView) (p : Placement) : Prop :=
  ∀ ⦃T t X x⦄ ⦃B : RepresentativeSequence Ang⦄
    ⦃β : Relay.Ang⦄, Within f T t → VRep X x → x ∈ s.g.W → Represents B β →
    let w := (x, s.g.phase x + β)
    VRep (fun i => (v i).y (T i) (X i, B i)) (p.Y (t, w)) ∧
    MRep (fun i => (v i).F (T i) (X i, B i)) (p.F (t, w)) ∧
    VRep (fun i => (v i).η (X i, B i)) (p.η w)

/-- Position and phase correspondence for a whole scale sequence.
Includes both full and probe-free views. On phase: we only require
matching increments, horizontally and starting from angular cells. -/
structure Seats (s : Scene) (c : Cameras) (f : RepresentativeSequence Staff) : Prop where
  a : Represents (fun i => (f i).a) s.enter
  b : Represents (fun i => (f i).b) s.g.stop
  workspace {X x} : VRep X x → x ∈ s.g.W → (Ev i, X i ∈ (c i).C 800)
  active (X) : (Ev i, X i ∈ cabins (c i) 200) → ∃ x ∈ s.active, VRep X x
  angles {X x} : VRep X x → (Ev i, X i ∈ (c i).A 200) → x ∈ s.g.lanes
  slopes {X x} : VRep X x → (Ev i, X i ∈ (c i).A 200) →
    ∀ {D d}, VRep D d → (d, 0) ∈ hops →
      Represents (fun i => (c i).phase ((c i).lane (X i 2)) (D i))
        (s.g.phase (x + d) - s.g.phase x)
  actual : Mimics s f (fun i => (f i).toStaffView) s.actual
  muted : Mimics s f (fun i => (f i).o) s.muted

/-- Rough response assumptions for coercivity, with
the high-mode discount purchased by the weights. -/
def Bonus (s : Scene) (c : Cameras) (f : RepresentativeSequence Staff) : Prop :=
  (∀ᶠ b in atTop, ∀ᶠ h in atTop, Bare s.g b h) ∧
  ∃ focus : 𝓡 → 𝓡,
    Toll.Reads focus (fun i => (c i).w) (fun i => (f i).a) (fun i => (f i).b) ∧
    (∀ᶠ h in atTop, High s.g (fun x => focus (x 2)) h)

namespace Invitation

variable (s : Scene) (c : Cameras) (f : RepresentativeSequence Staff)

/-- Wind agreement through actual active labels (physical section).
We require the two budgets at the pivot, so a curb front dies down there. -/
def Winds (i : Invitation) (w : RepresentativeSequence WallField) : Prop :=
  ∀ ⦃T t Y⦄, Within f T t → ∀ x ∈ s.active,
    let y := s.g.sect 0 s.actual.Y (t, x)
    VRep Y y →
      (t ≤ s.pivot → VRep (fun n => w n (T n) (Y n)) (i.front (t, y))) ∧
      (s.pivot ≤ t → VRep (fun n => w n (T n) (Y n)) (i.back (t, y)))

/-- Preview: the input launch represents the initial mass
(in Cartesian coordinates; at entrance the nominal position
map on wall labels is the identity). -/
abbrev Previews (π : RepresentativeSequence (R3 → R3)) (k : PacketField) : Prop :=
  ∀ ⦃Y y⦄, VRep Y y → VRep (fun i => π i (Y i)) (mass s s.actual k 0 (s.enter, y))

/-- Launch: echo with a sharp packet; known or cast from a model;
otherwise empty. -/
def Launches (π : RepresentativeSequence (R3 → R3)) : Invitation → Prop
  | .echo => Ev i, Entry.Marked (c i) (π i)
  | .known k _ | .cast k _ _ => Previews s π k
  | _ => Ev i, π i = 0

structure Granted (π : RepresentativeSequence (R3 → R3))
    (w : RepresentativeSequence WallField) (i : Invitation) : Prop where
  valid : i.Valid s
  launches : i.Launches s c π
  winds : i.Winds s f w

end Invitation

/-- Agreement in value through the entire compact momentum,
in physical space. -/
def Matches (f : RepresentativeSequence Staff)
    (m : RepresentativeSequence WallField) (ζ : ℝ) (M : Stream) : Prop :=
  ∀ ⦃T t Y y⦄, Within f T t → VRep Y y →
    VNear (fun i => place (f i) (m i) (T i) (Y i)) (M (t, y)) ζ

/-- Regression to the inviscid deck licenses two kinds of charges:

* coercivity, a raw (eventually) estimate through the envelope;
* momentum prediction at deck level (through Col values of the
  compact momentum, without claiming emission match here).

The former is used in the solver. The latter takes in a sequence
of solver outputs and corresponding eligibility data on launches,
incident and models. -/
structure Pilots (s : Scene) (c : Cameras) (f : RepresentativeSequence Staff) : Prop where
  coerces : Ev i, Coerces (c i) (f i)
  grants (W : RepresentativeSequence ℝ) {r : 𝓡} : Represents W r → ∀ π w m,
    (Ev i, Loaded (c i) (f i) (W i) (π i) (w i) (m i)) →
    ∀ i : Invitation, i.Granted s c f π w →
      let ζ := (‖r‖ ^ 2)⁻¹
      ∃ M, Forecast s i ζ M ∧ Matches f m ζ M

end PressureFeedback.ChamberPackets.Cargo

end

end OAI.MathematicalPhysics.NavierStokes
