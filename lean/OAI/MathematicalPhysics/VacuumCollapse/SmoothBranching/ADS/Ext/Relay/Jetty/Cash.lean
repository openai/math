module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsTide

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Jetty.Bank
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Jetty.Path
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Coupon.StagecastCurrency
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RRoomCapStageChamber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.BinderFront
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet.FacetClasp

/-!
# Relay path requests

Vocabulary for the path geometry at a stage in the compact iterations.

* Activation: overlap paths at relay layers.
* Waste banks at dawn: use the cumulative footprint scores,
  as well as some of the annular vocabulary; keep an additional
  chamber protected.

Path requests at renewal use the `BandBond` on the `treat` score.
See also `Basin.Bank`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Jetty

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc Silo Room

variable [Request] [Design] [Forecast]

section

variable [Block] [Zoom]

def echo (b : Brochure) (x y : Node) : Prop :=
  ∃ t, AxK.shiftT t x.2 = y.2 ∧ Wallet.Tick b x.1 y.1 t

/-- Eligible wings and cumulative scores can support covering and
paths. The periods to be respected may be given separately, and must
imply the echo relation for this geometry. We anticipate stability
of the cumulative score upon reaching the current rank. -/
abbrev Badge [D.Geo.Widget] [Press] [Loom] (b : Brochure) (j : Year.Rank) : Prop :=
  let prior := fun x : Node => b.through ((j.val : ℤ) - 1) x.1 x.2
  ∀ R : Node → Node → Prop, (∀ x y, R x y → echo b x y) →
    Durable R (b.slip.x * c 100) prior →
    Receipt R (b.slip.x * c 100) b.hall.h
      (fun p : Year.Color × Bool => ⟨j, p.1⟩ ∈ Press.cells .full)
      (fun p v => (Press.staveK b.print (b.ledger v) .full ⟨j, p.1⟩).wing p.2)
      prior (fun x => b.through j.val x.1 x.2)

variable [D.Geo.Widget] [Press] [Loom]

/-- Dawn commitment with the scores. -/
abbrev Face (b : Brochure) (upper : Set (KV 4)) :=
  Admit b.hall b.slip.dial (fun j => b.through j 0) upper

/-- Tap points at dawn. -/
def Taper [T.Disk.Engine] (b : Brochure) (j : Year.Rank) : Set (KV 4) :=
  {x | ∃ i ∈ Silo.cells .main .full, i.rank = j ∧ j ≤ 8 ∧ D.Geo.row i ≠ .lip ∧
    ∃ e v a, let w := (b.stave .full i v).wing e
      w.chart.pos a = x ∧ 0 < w.chart.light a ∧ 0 < w.shine a.1 ∧
        0 < w.canvas a ∧ w.canvas a ≤ 0.94}

/-- Height restriction on a chamber we add to `Face`. -/
def Height [Grain] [Peaks] (b : Brochure) (upper : Set (KV 4)) : Prop :=
  ∀ x ∈ upper, CapStage.hood (K.real Grain.p) 0.625 x ∨
    Peaks.peakK (AxK.sdir x 2) - b.hall.d ^ s 264 ≤ b.hall.R x

end

variable [Block] [Grain] [D.Geo.Widget] [Press] [Loom] [Station.Backdrop]
  [Vista] [T.Disk.Engine]

def pipe : Banks.Pipe :=
  ⟨T.sZ, K.real Grain.ep, K.real Grain.p⟩

/-- The answer for dawn requests. -/
structure Purvey (b : Brochure) (upper : Set (KV 4)) : Prop where
  bank : ∃ d, Bond b.hall (Face b upper) (Taper b) pipe d
  /-- In particular we have commitment in the low part of the through-wall
  footprint (away from the main pocket and the satellites). -/
  face {x} :
    b.hall.d ^ s 630 ≤ b.hall.level x → b.hall.off x ≤ 0.8 →
    (b.atlas 0).through 8 x ≤ 17.5 → x ∈ Face b upper 9

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Jetty
