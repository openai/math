module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposurePayload
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.Payload
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.Payload
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.SmoothPayloads
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PacketJourneySegments


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.CascadeTransport

open Analysis.AsymptoticField RegularStages CapsuleExposure
open ResponseSwitch (Phase)

variable [Scale] [Params] [Width]

/-- Point of departure. -/
abbrev embarks : Leg → Dock
  | .arrive => .issue
  | .toMain | .sail => .send
  | .issue => .pass

/-- Point of arrival. -/
abbrev lands : Leg → Dock
  | .arrive => .accept
  | .toMain | .sail => .pass
  | .issue => .issue

/-- Direct (early) or side (late). -/
abbrev route : Leg → Phase
  | .toMain => .early
  | _ => .late

/-- Crews assigned in the layout to this route. -/
abbrev rides (l : Leg) : Crew → Prop := Crew.carries (route l)

abbrev Cell (p : Phase) (i : ℕ) := (Width.table i).Port p

/-- Local water in unposed coordinates (per-cell). -/
abbrev Near (p : Phase) : VS :=
  VS.of (ColArray (Cell p) (fun _ => Breeze 1000000))

/-- Local water and remote water (velocity in slot coordinates). -/
abbrev Water (p : Phase) := Near p ×ₚ Fax

abbrev Tide0 := Water .late
/-- For Sail and ToMain. -/
abbrev Tide1 := Water .late ×ₚ Water .early
abbrev Tide2 := Water .late ×ₚ AmbientField.Wall

/-- Exterior except water. -/
abbrev Climate : Leg → VS
  | .arrive => FrameRegistration.Jet
  | .toMain | .sail => FrameRegistration.Feed1
  | .issue => FrameRegistration.Feed2 ×ₚ Fax

/-- Rate excess, similarity of this group, main similarity. -/
abbrev Steam := FrameRegistration.Rate ×ₚ FrameRegistration.Chart ×ₚ FrameRegistration.Chart

abbrev Air (l : Leg) := Climate l ×ₚ Water (route l)
abbrev Load (l : Leg) (k : Crew) := Air l ×ₚ Batch (embarks l) k

/-- Path of trimmed packets throughout the leg. -/
abbrev Track (l : Leg) (k : Crew) : VS :=
  VS.of (ColArray (Idx k) (fun i => PktStream 1000000 (radius (lands l) i)))

/-- Method of travel, available once we have bookings (see `Express`, `Fleet`).
Made total in the crew argument: also defined on crews not traveling on this
leg, simplifying the API. -/
structure Method (l : Leg) where
  gate : (Air l).X → Prop
  ride (k : Crew) : Load l k ⇝ Batch (lands l) k

/-- Bookings to Main and hence this ride available early in calibration. -/
class Express where
  thru : Method .toMain

/-- Bookings for the side routes become available at a later waypoint.
Also emits the wall variables (before multiplying by visibility)
and field proxy by a parallel call. -/
class Fleet where
  a : Method .arrive
  s : Method .sail
  i : Method .issue
  splash0 : Load .arrive .sign ⇝ Tide0 ×ₚ Fax
  splash1 : Load .sail .sign ⇝ Tide1 ×ₚ Fax
  splash2 : Load .issue .sign ⇝ Tide2 ×ₚ Fax

abbrev method [Express] [Fleet] : (l : Leg) → Method l
  | .arrive => Fleet.a
  | .toMain => Express.thru
  | .sail => Fleet.s
  | .issue => Fleet.i

abbrev ride [Express] [Fleet] (l : Leg) (k : Crew) := (method l).ride k
abbrev Gate [Express] [Fleet] (l : Leg) := (method l).gate

/-! ## Bundling ride operations into one call per leg -/

/-- Side carriers used by the game on all three side legs. -/
abbrev Side (d : Dock) :=
  (Batch d (.bank .late) ×ₚ Batch d (.bank .early) ×ₚ Batch d .data) ×ₚ
    Batch d .mic ×ₚ Batch d .sign

/-- Plus queue (to the seam). -/
abbrev SideQ (d : Dock) := Side d ×ₚ Batch d .queue

abbrev Direct (d : Dock) :=
  (Batch d (.bank .early) ×ₚ Batch d .data) ×ₚ Batch d .analog ×ₚ Batch d .seed

/-- Bundle two operations sharing the first input component. -/
def both {A B C D E : VS} (f : A ×ₚ B ⇝ D) (g : A ×ₚ C ⇝ E) :
    A ×ₚ B ×ₚ C ⇝ D ×ₚ E where
  Ok x := f.Ok (x.1, x.2.1) ∧ g.Ok (x.1, x.2.2)
  out x := (f.out (x.1, x.2.1), g.out (x.1, x.2.2))
  push x v := (f.push (x.1, x.2.1) (v.1, v.2.1), g.push (x.1, x.2.2) (v.1, v.2.2))

def Method.side {l : Leg} (m : Method l) :
    Air l ×ₚ Side (embarks l) ⇝ Side (lands l) :=
  both (both (m.ride (.bank .late)) (both (m.ride (.bank .early)) (m.ride .data)))
    (both (m.ride .mic) (m.ride .sign))

def Method.sideQ {l : Leg} (m : Method l) :
    Air l ×ₚ SideQ (embarks l) ⇝ SideQ (lands l) :=
  both m.side (m.ride .queue)

def Method.direct {l : Leg} (m : Method l) :
    Air l ×ₚ Direct (embarks l) ⇝ Direct (lands l) :=
  both (both (m.ride (.bank .early)) (m.ride .data)) (both (m.ride .analog) (m.ride .seed))

def ship0 [Fleet] : Air .arrive ×ₚ Side .issue ⇝ Side .accept := Fleet.a.side
def shipM [Express] : Air .toMain ×ₚ Direct .send ⇝ Direct .pass := Express.thru.direct
def ship1 [Fleet] : Air .sail ×ₚ SideQ .send ⇝ SideQ .pass := Fleet.s.sideQ
def ship2 [Fleet] : Air .issue ×ₚ SideQ .pass ⇝ SideQ .issue := Fleet.i.sideQ

omit [Params] [Width] in
theorem both_at {A B C D E : VS} (f : A ×ₚ B ⇝ D) (g : A ×ₚ C ⇝ E)
    (x : Dot (A ×ₚ B ×ₚ C).X) (y : Dot (D ×ₚ E).X) :
    (both f g).At x y ↔
      f.At ⦗x.l, x.r.l⦘ y.l ∧ g.At ⦗x.l, x.r.r⦘ y.r := by
  constructor
  · rintro ⟨⟨hf, hg⟩, rfl⟩
    exact ⟨⟨hf, rfl⟩, ⟨hg, rfl⟩⟩
  · rintro ⟨⟨hf, h⟩, ⟨hg, k⟩⟩
    exact ⟨⟨hf, hg⟩, congrArg₂ Dot.pair h k⟩

end StableCascade.CascadeTransport

end

end OAI.MathematicalPhysics.NavierStokes
