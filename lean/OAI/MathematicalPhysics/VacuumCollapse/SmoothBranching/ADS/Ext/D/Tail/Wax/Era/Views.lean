module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Wax.Era.Costs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DScopeWide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.BinderFront
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Shell
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# The year's ticket and wake zones

Spacetime zones (including their relative infinitesimal halos):

* `U`: from just past the deepest test level and up;
* `J`: part of that up to a shallow edge;
* `V`: in U, below a second (even shallower) edge, off a certain aperture.

These are wide at a width cheap compared with editing and thinking
in the wake. We'll use a trim of the full annual palette retaining
just two ranks.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Wax.Era

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped XPay
open Ultra ZoomCalc Silo
open scoped Matrix
open T.Glide
variable [Request] [Design] [Forecast] [Zoom] (e : Era)

abbrev baseline : K := 0.103e-6 * e.W
abbrev ledge : K := 2.5 * e.u
abbrev U := Scope.above e.ann e.baseline
abbrev V := Scope.outer e.ann e.y.dial e.baseline
abbrev J := Scope.strip e.ann e.baseline e.ledge

/-- Optical view. -/
abbrev Ω : Set (Plate.Full K) :=
  Plate.fullBand ∩ Prod.fst ⁻¹' e.J

abbrev ticket : Ticket := ⟨e.print, e.hall, e.y⟩
abbrev b : Brochure := ⟨e.ticket, e.ledger⟩

/-- For long comparisons involving only one ticket, no actual second
ticket needed. -/
abbrev zTicket : Ticket := ⟨e.print, e.hall, e.z⟩
abbrev dummy : Brochure := ⟨e.zTicket, e.ledger⟩

abbrev reach [D.Geo.Widget] [Relay.Loom] : Reach :=
  fun v j => e.b.through j v

section

variable [Block] [Relay.Press] [T.Disk.Engine]

abbrev active := Silo.cells e.hall.lane .full
def retained := e.active.filter fun i => i.rank = 0 ∨ i.rank = 4

theorem mem_retained {i} : i ∈ e.retained ↔ i ∈ e.active ∧ (i.rank = 0 ∨ i.rank = 4) :=
  Finset.mem_filter

theorem retained_sub : e.retained ⊆ e.active := Finset.filter_subset _ _

end

variable {e} {x : K4}

theorem J_sub : e.J ⊆ e.U := Set.inter_subset_left

theorem V_sub : e.V ⊆ e.U := Set.inter_subset_left.trans Set.inter_subset_left

theorem in_U : x ∈ e.U ↔ Fuzzy (0.103e-6 * e.W) (e.level x) := Iff.rfl

theorem in_J : x ∈ e.J ↔
    Fuzzy (0.103e-6 * e.W) (e.level x) ∧ Fuzzy (e.level x) (2.5 * e.u) :=
  Iff.rfl

theorem in_V : x ∈ e.V ↔
    (Fuzzy (0.103e-6 * e.W) (e.level x) ∧ Fuzzy (e.level x) (2 * e.DL)) ∧
    ¬ e.Aperture 240 x :=
  Iff.rfl

theorem in_Ω {z} : z ∈ e.Ω ↔ ExactPrice 0 z.2 ∧ z.1 ∈ e.J := Iff.rfl

theorem rwth_width (e : Era) : e.rwth ≤ Scope.width e.y := by xpay e.y.pos []

theorem width_pos (e : Era) : 0 < Scope.width e.y := by xpay e.y.pos []

namespace Calibrated
open scoped Doors

variable (h : e.Calibrated)

include h

theorem base_gate : Fuzzy (1.0e-9 * e.W) (0.103e-6 * e.W) := by doors [h.lengths]

theorem gate : Fuzzy (0.10e-6 * e.y.nextDial.W) e.baseline := by
  unfold baseline
  rw [← h.W_next]
  doors [h.lengths]

theorem room_U' : Scope.Room e.rwth e.U :=
  fun _ hx _ hy => h.move_lower hy h.base_gate hx

theorem room_J' : Scope.Room e.rwth e.J := by
  intro x hx y hy
  refine ⟨h.room_U' _ hx.1 hy, ?_⟩
  exact h.move_upper (t := 2.5 * e.u) hy (by doors [h.lengths]) hx.2

theorem room_U : Scope.Room (Scope.width e.y) e.U :=
  h.room_U'.mono e.rwth_width

theorem room_J : Scope.Room (Scope.width e.y) e.J :=
  h.room_J'.mono e.rwth_width

theorem room_Ω : ∀ z ∈ e.Ω, disc (Scope.width e.y) z ⊆ e.Ω := by
  intro z hz z' hm
  obtain ⟨ha, hb⟩ := in_Ω.mp hz
  refine in_Ω.mpr ⟨?_, h.room_J _ hb (High.fst hm)⟩
  rw [show z'.2 = z.2 + (z'.2-z.2) by abel]
  exact ha.add ((High.snd hm).mono e.width_pos.le)

theorem room_V (weather : Scope.Weather e.ann e.y) :
    Scope.Room (Scope.width e.y) e.V :=
  weather.room_wax_outer h.gate

theorem time_J (t x) : AxK.shiftT t x ∈ e.J ↔ x ∈ e.J := by
  rw [in_J, in_J, h.time]

theorem rot_J (t x) : AxK.rot t x ∈ e.J ↔ x ∈ e.J := by
  rw [in_J, in_J, h.rot]

theorem J_win (hx : x ∈ e.J) :
    x ∈ e.win (0.10e-6 * e.W) (2.51 * e.u) := by
  doors [in_J.mp hx, h.lengths]

theorem V_win (hx : x ∈ e.V) :
    x ∈ e.win (0.10e-6 * e.W) (2.01 * e.DL) := by
  doors [(in_V.mp hx).1, h.lengths]

theorem J_V (hx : x ∈ e.J) : x ∈ e.V ↔ ¬ e.Aperture 240 x := by
  rw [in_V]
  exact and_iff_right (by doors [in_J.mp hx, h.lengths])

end Calibrated

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Wax.Era
