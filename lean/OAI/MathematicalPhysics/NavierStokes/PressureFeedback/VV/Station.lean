module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VV.Harness
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VR.Reel
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WindingPlacementNeck
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SupplementaryPaths.Journey
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.View


open OAI.Analysis.AsymptoticField PlanarIsometry
open SeparatedParameters
open SmoothRepresentative
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.VV
open Hyperfinite hiding Ang
open Set Cadence BufferedCylinder LaunchDepth WindingPlacement LaunchLabels LaunchLabels.Address
open MovingDomain
open VR
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

/-- Placement on sections. -/
abbrev seat (y : Footage) : Pose Ang :=
  fun β z => y.Y (z.1, z.2, β)

/-- Geometry inputs to a second tour. Workspace `Ω`, desired handoff
shift `bias` at station, footage on local legs and at station. -/
structure Carriage where
  Ω : Set AsymptoticVector3
  bias : 𝓡 → AsymptoticVector2
  localY : ℕ → Footage
  station : Footage

/-- Static change of labels, both placement and auxiliary field
(which can be provided separately; not needed in the motion statements). -/
def reindex (r : AsymptoticVector3 → AsymptoticVector3) (y : Footage) : Footage where
  Y x := y.Y (x.1, r x.2.1, x.2.2)
  u x := y.u (x.1, r x.2.1, x.2.2)

section
variable [Params] [Act]

/-- Station piece uses the tail rotor (station took the handoff bias). -/
def Tour.rotor (t : Tour) (i : ℕ) : Rotor :=
  if i < nodeV then t.leg i else t.tail

theorem Tour.rotor_leg (t : Tour) {i} (hi : i < nodeV) :
    t.rotor i = t.leg i := ite_eq_left hi

theorem Tour.rotor_tail (t : Tour) :
    t.rotor nodeV = t.tail := ite_eq_right (lt_irrefl _)

namespace Carriage
variable (c : Carriage)

/-- Footage used on a piece.
Separate dispatch, so placement operations are definitionally
independent of auxiliary fields. -/
def piece (i : ℕ) : Footage where
  Y := if i < nodeV then (c.localY i).Y else c.station.Y
  u := if i < nodeV then (c.localY i).u else c.station.u

theorem piece_eq (i : ℕ) : c.piece i = if i < nodeV then c.localY i else c.station := by
  by_cases h : i < nodeV <;> simp only [piece, h, ↓reduceIte]

theorem piece_leg {i} (hi : i < nodeV) :
    c.piece i = c.localY i := (c.piece_eq i).trans (ite_eq_left hi)

theorem piece_station :
    c.piece nodeV = c.station := (c.piece_eq _).trans (ite_eq_right (lt_irrefl _))

end Carriage
end

variable [a : Params] [Day] [Hall] [Act] [Address] [Encore] [LaunchDepth.Cabinet]

abbrev route : SupplementaryPaths.Roll := ⟨t2, nodeV⟩

/-- Launch positions for the relabeled motion. -/
abbrev Tour.depart (t : Tour) : SupplementaryPaths.Placement :=
  fun i => gate₂ i ∘ (t.leg i).send

namespace Carriage
variable (c : Carriage)

/-- Input launch positions, accounting for the shift at station. -/
def anchor : SupplementaryPaths.Placement := fun i =>
  if i < nodeV then gate₂ i else gate₂ i ∘ shift c.bias

theorem anchor_leg {i} (hi : i < nodeV) :
    c.anchor i = gate₂ i := ite_eq_left hi

theorem anchor_station :
    c.anchor nodeV = gate₂ nodeV ∘ shift c.bias := ite_eq_right (lt_irrefl _)

/-- The joined footage, from a given launch. -/
def aboard (t : Tour) (i : ℕ) : Footage where
  Y := route.join (fun j => (reindex (t.rotor j).send (c.piece j)).Y) i
  u := route.join (fun j => (reindex (t.rotor j).send (c.piece j)).u) i

/-- The motion from launch zero. -/
abbrev movie (t : Tour) := c.aboard t 0

/-! ## Buying a ticket -/

/-- Hypotheses to make a tour. Supply local placements on the disk,
including gate agreements and quantitative control (`Drive`);
include agreement, up to the shift, at station. -/
structure Fit (H : ℝ) : Prop where
  op : OpenRep c.Ω
  range : Range c.Ω
  bias : Bias Run.second.P (R₂ nodeV) c.bias
  drive : Drive .second H (seat ∘ c.localY)
  meet (β) : EqOn (seat c.station β)
    (relabel (shift c.bias) (seat (c.localY nodeV) β)) (Track.shortBand t2 nodeV ×ˢ c.Ω)

/-- Receipts from the tour. Through each piece we have:

* angle-independent change of labels;
* workspace preserved; active unmoved.
-/
structure RollsOut (t : Tour) : Prop where
  tour : ∃ H, c.Fit H ∧ Rides .second H (seat ∘ c.localY) c.bias t
  stays {i} : i ≤ nodeV → BijOn (t.rotor i).send c.Ω c.Ω
  here {i} : i ≤ nodeV → EqOn (t.rotor i).send id (c.Ω ∩ active)
  patch {i j} : i ≤ j → j ≤ nodeV →
    EqOn (c.aboard t i).Y (reindex (t.rotor j).send (c.piece j)).Y
      (scope (route.patch i j) c.Ω)
  look_through {s} : s ∈ Ports.hours ∩ (Track.suffixBand t2) nodeV →
    ∀ p ∈ c.Ω, ∀ β, (c.movie t).Y (s, p, β) = c.station.Y (s, t.tail.send p, β)

/-! ## Motion -/

section
open Ports Repinning
variable [Repinning.Base]
variable (K : Set AsymptoticVector3) (P : AsymptoticVector3 → 𝓡) (x : Pack) (β : Ang)

/-- Work at one offset. Pieces including station through workspace;
zero forcing. -/
structure Plays : Prop where
  core : K ⊆ active
  cast : SupplementaryPaths.Cast route c.Ω K c.anchor P (fun i => seat (c.piece i) β) x 0

/-- Euler receipts on the joined placement for this offset;
the self field agrees with that on pieces. -/
structure Travel (t : Tour) : Prop where
  journey : SupplementaryPaths.Journey route c.Ω K t.depart P (fun i => seat (c.aboard t i) β) x 0
  route_ok : ∃ W ε, route.OK W ε
  aura {i j} : i ≤ j → j ≤ nodeV →
    EqOn (SupplementaryPaths.aura c.Ω (seat (c.aboard t i) β))
      (SupplementaryPaths.aura c.Ω (seat (c.piece j) β)) (route.patch i j)

end

/-! ## Geometry -/

section
variable (s : Screen)

/-- Screen and marker hierarchy. -/
structure Decked : Prop where
  patch : Patch s c.Ω
  tight {p} : p ∈ c.Ω → tight s p → p ∈ active

variable [Interlude]

/-- Look on every relevant piece. Includes the strong passive
geometry before relabeling. -/
structure Painted : Prop extends c.Decked s where
  leg {i} : nodeF ≤ i → i < nodeV →
    LookBlue s (Track.pairBand t2 i) c.Ω (d₂ true i) (c.localY i) active (R₂ i)
  station : LookBlue s (Track.screen t2 nodeV) c.Ω
    (d₂ true nodeV) c.station active (R₂ nodeV)
  zero (i) : (c.localY i).u = 0
  fades (b) : ‖b - t2.gate nodeV‖ < Cadence.collar →
    ∀ p ∈ c.Ω, ∀ β, c.station.u (b, p, β) = 0

abbrev suffixTime := Ports.hours ∩ (Track.suffixBand t2) nodeF

/-- Thus through the relevant suffix. And seam with station. -/
structure PaintedTrue (t : Tour) : Prop where
  look : Look s suffixTime c.Ω (d₂ true 0) (c.movie t)
  seam {b} : b ∈ Ports.hours ∩ (Track.suffixBand t2) nodeV →
    Seam active c.Ω c.station (c.movie t) b

end

/-! ## Getting the lens on target -/

open LayerGeneration Ticket

/-- A position in the local pure charts.
Only needed through the pieces up to node F. -/
structure Spot (i : ℕ) (β : Ang) (q : SupplementaryPaths.Motion) : Prop where
  reg : RegularOn q (Track.pairBand t2 i ×ˢ c.Ω)
  at' {b p} : b ∈ (Track.pairBand t2) i → p ∈ c.Ω →
    q (b, p) ∈ Address.disk ∧ seat (c.localY i) β (b, p) = S₂ i b (q (b, p))

abbrev snapshots := ℕ → Pose Ang

variable [Ticket]

/-- Final local warm chart. -/
def findSpot (q : snapshots) (x : AsymptoticVector3 × Ang) :=
  q nodeF x.2 (t2.gate nodeF, x.1)

def offset (q : snapshots) (x : AsymptoticVector3 × Ang) :=
  hor (hat (findSpot q x)) - hor (hat x.1)

/-- Chart positions up to F; fine horizontal offsets at F. -/
structure Spotted (s : Screen) (q : snapshots) : Prop extends c.Decked s where
  spot {i} : i ≤ nodeF → ∀ β, c.Spot i β (q i β)
  start (β) : EqOn (MovingDomain.freeze (q 0 β) t2.launch) id c.Ω
  signal : Signal s univ c.Ω (still (offset q))
  passive : Rates s univ (c.Ω \ active) (flashRate (R₂ nodeF)) (still (offset q))
  tiny (x) : x.1 ∈ c.Ω → ‖offset q x‖ ≤ (bill 865)⁻¹
  decay (x) : x ∈ scope univ c.Ω → ∀ i, Decay fun z => still (offset q) (cycle x z) i

/-- Registration claim. The lens residual includes the horizontal
shift of the hats, after removing the rotor bias **at F**.
The sample uses **initial** longitude. -/
def stage (q : snapshots) (t : Tour) (stream : AsymptoticVector3 × Ang → 𝓡) : VR.Stage where
  stream := stream
  off := off
  frame := L
  bias z := Ticket.c z + L z *ᵥ (t.leg nodeF).bias z
  residual x :=
    let r := (t.leg nodeF).send x.1
    hor (hat (findSpot q (r, x.2))) - hor (hat x.1) - L (x.1 2) *ᵥ (t.leg nodeF).bias (x.1 2)
  ax := Address.axial

open ChamberPackets.Entry View

variable [View]

/-- What the lens needs: for any self field read by this motion.
Position on label `p` here means true position. -/
structure Sees (s : Screen) (t : Tour) (l : VR.Stage) : Prop where
  focus : l.Focus s c.Ω
  origin {p} : p ∈ c.Ω → ‖l.origin p - hor (hat p)‖ < ‖Ticket.w‖
  position {b p} : b ∈ S.I → p ∈ c.Ω → ∃ x ∈ S.A, S.T b x = (c.movie t).Y (b, p, 0)
  path {p} (hp : p ∈ c.Ω) (F : Fire) :
    let y := fun b => (c.movie t).Y (b, p, 0)
    (∀ b ∈ S.I, HasDerivAt y (S.v F b (y b)) b) →
    Path S F (y S.f) (l.sample p)

end Carriage

/-! ## Conclusion -/

open Carriage LayerGeneration

/-- The tour and travel exist. -/
class Bridge [Repinning.Base] : Prop where
  engage {c : Carriage} {H} : c.Fit H → ∃ t, c.RollsOut t
  play {c : Carriage} {t K P x β} :
    c.RollsOut t → c.Plays K P x β → c.Travel K P x β t

/-- Geometric receipts, after relabeling and joining. -/
class Finish [Interlude] [View] [Ticket] : Prop where
  see {c : Carriage} {s t} : c.RollsOut t → c.Painted s → c.PaintedTrue s t
  aim {c : Carriage} {s q t} : c.RollsOut t → c.Spotted s q →
    ∀ stream, c.Sees s t (stage q t stream)

end PressureFeedback.VV

end

end OAI.MathematicalPhysics.NavierStokes
