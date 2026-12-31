module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Packet.BankCairn
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Docket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.VenueLane
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastHush
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones.Slide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones.Wage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Marshal.Ready

/-!
# Funds vocabulary: sharp motion tests

What climates are available in the preparatory calculations; and
credentials for working in these climates. See ADS `rell`, `rattach`.

In addition to the panels and other regions described by relay
geometry, quiet tests adapted to the annulus will be supported for
the stationary preparation through the wall.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Zones Relay

def Case.admits : Case → VenueLane → Prop
  | .crisp, .cap | .crisp, .opening | .ice, .porch | .white, .floor => True
  | .wide, .face .wide a | .high, .face .upper a | .sharp, .face .lower a => a ∈ levels
  | _, _ => False

namespace Packet

variable [Request] [Design] [Forecast] [Block]
variable [Grain] [Peaks] [Facia] [Keel] [Relay.Loom]
variable [Zoom]

/-- Sharp tests available in the indicated case. -/
inductive Climate (p : Packet) (k : Case) (dw : ℝ) (μ : K) : Weather → Prop
  | venue {j z} (hj : k.admits j) (ht : j = .opening → IsTop p.hall z) :
      Climate p k dw μ ⟨fun _ => j.probes (p.coupon k dw) μ z⟩
  | quiet (hk : k = .dawn ∨ k = .crisp) {q} (hq : Wage.quiet p.y.year 0 ≤ q) :
      Climate p k dw μ ((hush p.hall p.y).series q (Wage.step p.y.year))
  | union {w w' : Weather} (a : Climate p k dw μ w) (b : Climate p k dw μ w') :
      Climate p k dw μ (w.union w')

variable (p : Packet) (k : Case) (dw : ℝ) (μ : K)

def Lease : Prop :=
  (k.morning → (p.coupon k dw).Fresh) ∧
  (k.upper → (p.coupon k dw).Upper μ) ∧
  (k.lower → (p.coupon k dw).Lower)

variable [D.Geo.Widget] [Relay.Press] [T.Disk.Engine] [Inset]

structure Funds : Prop where
  use {w} : Climate p k dw μ w →
    w.OK ∧ (p.docket k).Windy w ∧
    ∀ a ∈ w.probes 0, ∀ t ∈ delta, (p.docket k).alpha (a t) = 1

end Packet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room
