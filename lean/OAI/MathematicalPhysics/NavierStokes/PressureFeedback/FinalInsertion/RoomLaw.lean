module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Room
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.WaveStackInsertion
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.RightInverseStations
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Specifying the symbol room

Through the vertical-width jump use a rough vertical rate
`Era.small`. For the stock charges on this same ring we'll have
a stronger width starting at the designated gate, enough to certify
the tune of even the final slot.

Only A lanes: these alone carry new slots. This gives a
convenient relative frame: subtract, at the stack root, the cleared
velocity at the actual position. It is irrotational in this part
of the cleared motion (`Opened.dry` in K.Agenda).

Also, identify the two-modes book with K installer desks.
The `false` run simply dispenses with the moon. `Location` and
`Settled` give these specifications independently; `room_D`
and `room_core` relate them.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.FinalInsertion

open Analysis.AsymptoticField Set NonlinearStack
open Real (exp)
open scoped FastCol

open Cadence PortEnvironment
open BufferedCylinder (Day Hall Signal Appointment)

/-!
## Symbol room placement and widths
-/

section

variable [Scale] [p : Params]

/-- The room's horizontal rate (reciprocal of spatial width). -/
def width := exp (0.979 * p.B 800)

/-- Rods, with specified vertical rate. -/
def labels (z : ℝ) : AsymptoticVector3 := fun i => if i = 2 then Geo.rod z else Geo.rod width

omit [Scale] in
lemma width_pos : 0 < width := Real.exp_pos _

lemma labels_pos (z) (i) : 0 < labels z i := by
  unfold labels
  split <;> exact cpowN_pos _

lemma labels_norm {z} (hz : 0 < z) (i) :
    ‖labels z i‖ = if i = 2 then z else width := by
  unfold labels
  split
  · exact Geo.norm_rod hz
  · exact Geo.norm_rod width_pos

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Act]

lemma width_wind [GridOK] [Separated p] : width ≤ Era.wind :=
  le_trans (by tfast) Era.vertical.1

variable [Material.Farm] [LaunchLabels.Address]

/-- Placement. -/
class Location [Room] : Prop where
  U : Room.world.U = Launch.K.clock.dom
  W : Room.world.W = yard 8 ∩ WindingPlacement.lanes false
  start : Room.world.start = Launch.K.onset
  bt : Room.world.bt = p.B 1091
  dx : Room.world.dx = labels Era.small
  da : Room.world.da = fun k => if 17 ≤ k then cpowN (p.B 765) else Geo.rod width
  core : Room.core = (yard 7.2 ∩ WindingPlacement.eraCore) ∩ WindingPlacement.lanes false
  dxStatic : Room.dxStatic = labels Era.wind

variable [Room] [Location]

lemma Location.dx_z [GridOK] [Separated p] :
    exp (p.B 811) ≤ ‖Room.dxStatic 2‖ := by
  rw [Location.dxStatic, labels_norm (width_pos.trans_le width_wind), ite_eq_left rfl]
  exact Era.vertical.1

lemma Location.rates [GridOK] [Separated p] (i) :
    width ≤ ‖Room.dxStatic i‖ ∧ ‖Room.dxStatic i‖ ≤ ‖Room.world.dx i‖ ∧
      ‖Room.world.dx i‖ ≤ exp (p.B 813) := by
  have ws := Era.vertical.2.1
  have wp := width_pos.trans_le width_wind
  rw [Location.dxStatic, Location.dx, labels_norm wp, labels_norm (wp.trans_le ws)]
  split
  · exact ⟨width_wind, ws, Era.vertical.2.2.trans (by tfast)⟩
  · exact ⟨le_rfl, le_rfl, by tfast⟩

lemma Location.da_pos (k) : 0 < Room.world.da k := by
  simp only [Location.da]
  split <;> exact cpowN_pos _

lemma Location.norm_da (k) :
    ‖Room.world.da k‖ = if 17 ≤ k then exp (p.B 765) else width := by
  simp only [Location.da]
  split
  · exact norm_cpowN _
  · exact Geo.norm_rod width_pos

end

theorem locate : WStep (BufferedCylinder.Day BufferedCylinder.Hall
    Encore Act Material.Farm LaunchLabels.Address)
    (Room : Location) := by
  filter_upwards with p
  intros
  -- Each field forced by the corresponding equation.
  exact
    let room : Room := ⟨⟨_, _, _, _, _, _⟩, _, _⟩
    ⟨room, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-!
## Installation desks
-/

variable [Scale] [p : Params]

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore]
  [Act] [BufferedCylinder.Signal] [BufferedCylinder.Appointment]
  [Material.Farm] [LaunchLabels.Address]

/-- The book comes from K; moon kept separately to also run dark. -/
class Settled [InsertionBounds] : Prop where
  base : InsertionBounds.base = Launch.K.desk
    (cargoK InsertionBounds.base.Y InsertionBounds.base.psi InsertionBounds.spot.color (some InsertionBounds.moon))
  spot : InsertionBounds.spot = Era.sun InsertionBounds.spot.color
  sun : Era.Sun InsertionBounds.spot.color
  moon : Era.Moon InsertionBounds.moon

variable [InsertionBounds] [Settled]

lemma station_eq (dark : Bool) : desk dark = Launch.K.desk
    (cargoK InsertionBounds.base.Y InsertionBounds.base.psi InsertionBounds.spot.color (if dark then some InsertionBounds.moon else none)) := by
  cases dark
  · rw [desk, Settled.base, Settled.spot]
    simp [Launch.desk, cargoK, Era.stars]
    rfl
  · exact Settled.base

lemma desk_tier (d) : (desk d).tier = .K := by rw [station_eq]; rfl

lemma desk_clock (d) : (desk d).clock = Launch.K.clock := by rw [station_eq]; rfl

lemma desk_dial (d) : (desk d).dial = Launch.K.dial := by rw [station_eq]; rfl

lemma desk_work (d) : (desk d).K = Launch.K.work := by rw [station_eq]; rfl

lemma desk_D (d) : (desk d).D = Launch.K.domain := by rw [station_eq]; rfl

lemma desk_U (d) : (desk d).U = Launch.K.clock.dom := by rw [station_eq]; rfl

lemma desk_launch (d) : (desk d).launch = Launch.K.onset := by rw [station_eq]; rfl

lemma desk_cap (d t) : (desk d).L.cap t = StressInverse.cap width
    (Era.cap t) := by rw [station_eq]; rfl

variable [Room] [Location]

lemma room_start (d) : Room.world.start = (desk d).launch := by rw [Location.start, desk_launch]

lemma room_time (d) : Room.world.U = (desk d).U := by rw [Location.U, desk_U]

lemma room_D (d) : Room.world.U ×ˢ Room.world.W ⊆ (desk d).D := by
  rw [Location.U, Location.W, desk_D, Launch.domain, ite_eq_left rfl]
  rintro _ ⟨ht, hx, ha⟩
  exact ⟨ht, hx, .inr (.inl ha)⟩

lemma room_core (d) : Room.world.U ×ˢ Room.core ⊆ (desk d).K := by
  rw [Location.U, Location.core, desk_work, Launch.work, ite_eq_left rfl]
  rintro _ ⟨ht, ⟨hx, hc⟩, -⟩
  exact ⟨ht, hx, .inr hc⟩

end PressureFeedback.FinalInsertion

end

end OAI.MathematicalPhysics.NavierStokes
