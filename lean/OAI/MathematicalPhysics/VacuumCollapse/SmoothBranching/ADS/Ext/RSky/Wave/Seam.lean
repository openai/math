module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Broad
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Vane.Top
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.HitTrack

/-!
# The static return

How the normalized graph with value defect turns into an actual
amendment of the plate. Certain release conditions in a smaller
band are for checkpointing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Set Filter

variable [Request] [Design] [Forecast] [Block] [Zoom]
variable (a : Wave)

/-- Slightly smaller band within core. -/
def home : Set K :=
  a.pad (Icc (0.094 - 0.1 * a.y.X⁻¹) (0.2409 + 0.1 * a.y.X⁻¹))

/-- Slightly inside axis. -/
def iris : Set K := a.pad (Iic (0.105 + 0.1 * a.y.X⁻¹))

variable [Bell] [AlmanacTables] [Harbor.Legacy]

/-- Static axial symmetry around corrected footprints of the gauge. -/
def Aura (H : Plate.Family K) (C : Gauge) : Prop :=
  ∀ x ∈ slab a.core, x.c ∈ a.axis →
    ∀ z ∈ disc (a.w 12) (a.point (C.source (x,0))), ∀ v, Plate.AxialAt (H v) z

/-- The static amendment and the sky marker `m`. The latter is only
for a single specialization (`v=0`). -/
structure Return (h : Hall K) (H : Plate.Family K) (b : Vane) (C : Gauge) (r : Note)
    (G : Plate.Family K) (m : Plate.Fn K) : Prop where
  jet : ∀ x ∈ slab a.home, (C.push (a.graph (H+G))).jet x = (a.tune x + r x, 0)
  tame : ∀ x ∈ slab a.home, tame (C.push (a.graph (H+G))) (0.5 * a.y.X⁻¹) x
  marked : ∀ x ∈ slab a.home, x.c ∈ a.iris → x.v = 0 →
    ∀ θ, m (Plate.rot θ (a.point (C.source (x,0)))) = 0
  regular : Plate.Regular0 (a.y.x * c 99.99) m
  time : Plate.Time a.z.time.inherited m
  texture : ∀ z ∈ Plate.slit, m z ≠ 1 →
    0.092 ≤ h.R z.1 ∧ h.R z.1 ≤ 0.109 ∧ Plate.AxialAt ((H+G) 0) z
  axis : ∀ v, ∀ z ∈ Plate.slit, h.R z.1 ≤ 0.1035 → Plate.AxialAt (G v) z
  joint : Plate.Joint (a.y.x * c 99.99) G
  paid : ∀ v, Plate.Paid (a.E/1e5) (G v)
  round : ∀ v t, Round a.y.time.inherited a.y.time.slow v t → Plate.Holds G v t
  lower : ∀ v, ∀ z ∈ Plate.slit, G v z ≠ 0 → 0.09 ≤ h.R z.1 ∧ h.R z.1 ≤ 0.241
  awash : ∀ v, ∀ z ∈ Plate.slit, G v z ≠ 0 →
    ∃ u, AxK.polar u = z.1 ∧ b.Awash v (Function.update u 2 ((u 2 - 3)/h.s))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Wave
