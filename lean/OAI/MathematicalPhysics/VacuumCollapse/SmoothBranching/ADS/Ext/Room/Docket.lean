module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Program
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Marshal.Syntax
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Inkpatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.BinderLobby

/-!
# Synthetic WKB call setup

Determine the selection of cells and set the geometry and economy
for a room configuration (`Packet.docket`). Solver auxiliary choices
are abstracted out here; the actual immutable data for the cells is
computed from the corresponding stand's ledger, as for a usual wave
calculation. There is also a pivot and a patch for working with metrics
only loosely controlled deep in the interior. See ADS `rell`, `rattach`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Crown Silo Marshal

/-- Auxiliary choices for working with the wave solver. -/
class Inset [Request] [Design] [Forecast] [Block] where
  aux [Zoom] (b : Brochure) (k : Case) (a : Year.Cell) : Aux Unit Unit

variable [Request] [Design] [Forecast] [Block]
variable [Relay.Press] [T.Disk.Engine]

namespace Case

/-- Selection of cells on the main lane. -/
def cells (k : Case) : Finset Year.Cell :=
  (Silo.cells .main k.survey).filter (fun a => k.hasRank a.rank ∧ ¬ D.Geo.isLip a)

theorem mem_cells {k : Case} {a : Year.Cell} :
    a ∈ k.cells ↔ a ∈ Silo.cells .main k.survey ∧ k.hasRank a.rank ∧ ¬ D.Geo.isLip a :=
  Finset.mem_filter

def selection (k : Case) (pair : Bool) : Cells
  | .now => k.cells
  | .ahead => if pair then k.cells else ∅

end Case

namespace Packet

variable [Zoom] (p : Packet) (k : Case)

def roster : Roster where
  y := p.y.year
  ahead := if p.pair then some p.z.year else none
  lam := p.lam
  cells := k.selection p.pair
  toll := k.toll p.y
  u := k.u p.y

theorem pair_of_occupied (h : (p.roster k).occupied .ahead) : p.pair := by
  by_contra H
  change (if p.pair then k.cells else (∅ : Finset Year.Cell)).Nonempty at h
  simp only [ite_eq_right H] at h
  exact Finset.not_nonempty_empty h

theorem year_eq (s) (hs : s = .ahead → p.pair) :
    (p.roster k).year s = (p.brochure k s).slip.year := by
  cases s
  · change (if p.pair then some p.z.year else none).getD p.y.year = p.z.year
    rw [ite_eq_left (hs rfl)]
    rfl
  · rfl

variable [D.Geo.Widget] [Inset]

def scene (s : Stand) : Crown.Scene Unit Unit where
  leaflet := (p.brochure k s).slip.leaflet
  lobby w := (p.brochure k s).lobby k.survey (w.2 ())
  aux := Inset.aux (p.brochure k s) k

/-- Set up a synthetic WKB computation. -/
def docket : Docket where
  toRoster := p.roster k
  scene := p.scene k
  pivot := Function.uncurry (p.pivot k)
  wall := Function.uncurry p.wall
  alpha := if k.morning then fun _ => 1 else fun x => ramp p.hall x.2

theorem lobby (s v) :
    (p.docket k).lobby s v = (p.brochure k s).lobby k.survey v := rfl

theorem patch_morning (h : k.morning) (g) : (p.docket k).patch g = g := by
  funext x
  apply Docket.patch_eq
  change (if k.morning then fun _ => 1 else fun x => ramp p.hall x.2) x = 1
  rw [ite_eq_left h]

theorem patchAt_later (h : k.morning = false) (v g) :
    (p.docket k).patchAt v g = inkpatch p.hall (p.wall v) g := by
  unfold Docket.patchAt
  dsimp only [docket]
  rw [ite_eq_right (by simp [h])]
  rfl

end Packet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room
