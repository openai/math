module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Coupon.RangeLease
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.FacetTithe

/-!
# Sweep region geometry

Interface of the sweep-region solver (`Range`). It includes:

* single-face geometry for three sweeps and coherence over
  year transitions (`Follows`);
* coherence between sweeps (`nest`), and a joint chord property at
  the very beginning (`Daybreak`);
* regions crossed by the moving wave pencils: erosion (`secure`)
  and expiration credits, on both days of a transition, in one
  case even using a previous-day face (`stale`).

Concretely the faces use the first day to define the region,
but use the last day's depth and retreat. The geometry includes
passing through the thin margins of these regions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Room Room.Zones Silo

variable [Request] [Design] [Forecast] [Block] [Grain] [Peaks] [Press] [Loom] [Facia] [Keel]

namespace Coupon

variable [Zoom]

def fades (P : Panel) (j : Year.Rank) : Prop :=
  match P with
  | .wide => j = 6 ∨ j = 8
  | .upper => j = 7 ∨ j = 9
  | .lower => j = 9

/-- Isolate a day. -/
def single (c : Coupon) (d : Bool) : Coupon :=
  ⟨c.day d, c.day d, false, c.dw⟩

/-- Compatibility over a transition from sweep face F to G. -/
structure Follows (F G : Face) : Prop where
  zone : ∀ a ∈ levels, G.zone a ⊆ F.zone a
  pocket : ∀ a ∈ levels, G.pocket a ⊆ F.pocket a
  cold : ∀ a ∈ levels, G.cold a 0.2 ⊆ F.cold a 0.2
  probes : ∀ a ∈ levels, G.baseProbes a ⊆ F.baseProbes a
  rate : F.frame.T ≤ G.frame.T

variable (c : Coupon) (μ : K)

/-- Geometry on one sweep face. -/
structure Shines (P : Panel) : Prop where
  ok : (c.face μ P).OK
  pays : (c.face μ P).pays (Wage.fee c.y.slip)
  length_le : (c.face μ P).len ≤ Wage.Wx c.y.slip
  target : ∀ x ∈ (c.face μ P).pocket 10, c.y.hall.floor x.2 ≤ 0.2
  horizontal : ∀ x ∈ (c.face μ P).hot 10, ∀ i,
    |(c.face μ P).normal x i - ray x.2 i| ≤ 1e-18
  secure (d v) {j} : Wallet.used P j → ∀ a ∈ levels, ∀ t ∈ thresholds,
    Wallet.secure (c.day d) v j {x | (v,x) ∈ (c.face μ P).cold a t}
  expires (d v) {j} : fades P j → ∀ a ∈ levels, ∀ t ∈ thresholds,
    Wallet.expires (c.day d) v j {x | (v,x) ∈ (c.face μ P).cold a t}
  pocket (d v) {j} : Wallet.used P j → ∀ a ∈ levels,
    Wallet.secure (c.day d) v j {x | (v,x) ∈ (c.face μ P).pocket a}
  into_pair : c.pair → Follows ((c.single false).face μ P) (c.face μ P)
  out_of_pair : c.pair → Follows (c.face μ P) ((c.single true).face μ P)

abbrev duo : Set Pin :=
  (c.face μ .upper).cold 8.5 0.2 ∩ (c.face μ .wide).cold 8.8 0.2

/-- Additional chord and clearance properties at the first step. -/
structure Daybreak : Prop where
  duel : ∃ s : Skein,
    s.Fits (c.face μ .upper) 8.5 (Wage.fee c.y.slip) ∧
    s.len ≤ Wage.Wx c.y.slip ∧
    (c.face μ .upper).zone 8.5 ⊆ c.duo μ ∪ s.core ∧
    s.core ∩ s.inlet ⊆ c.duo μ
  clear {v x y} : (v,x) ∈ c.duo μ →
    |radius x - 3| ≤ 0.38 → |radius y - 3| ≤ 0.38 →
    High (s 295) (y 0 - x 0) →
    High (s 295) (ray y - ray x) →
    (c.y.hall.R x ≤ c.y.hall.R y ∨ High (s 295) (c.y.hall.R y - c.y.hall.R x)) →
      (v,y) ∈ c.duo μ

/-- Geometry of the two upper faces. -/
structure HighReady : Prop where
  wide : c.Shines μ .wide
  hi : c.Shines μ .upper
  nest : ∀ a ∈ levels, (c.face μ .upper).probes a ⊆ (c.face μ .wide).probes a
  below {x} : x ∈ (c.face μ .upper).hot 10 → c.y.hall.R x.2 < 0.239
  daybreak : c.y.slip.age = 0 → c.pair = false → c.Daybreak μ
  passes : c.pair →
    ((c.single true).face μ .wide).zone 10 ⊆ ((c.single false).face μ .wide).cold 10 0.8
  stale : c.pair → ∀ v {j}, Wallet.used .wide j →
    Wallet.secure c.z v j {x | (v,x) ∈ ((c.single false).face μ .wide).cold 10 0.8}

/-- Geometry of the lower face. -/
structure LowReady : Prop where
  lo : c.Shines μ .lower
  above {x} : x ∈ (c.face μ .lower).hot 10 → 0.113 < c.y.hall.R x.2
  polar : ∀ x ∈ (c.face μ .lower).pocket 10,
    CapStage.hood (K.real Grain.p) 0.60 x.2
  expires (d v) {j} : j ≤ 7 →
    Wallet.expires (c.day d) v j {x | (v,x) ∈ (c.face μ .lower).pocket 10}

def Holds (P : Panel) : Prop :=
  ∀ x ∈ (c.face μ P).cold 8.5 0.2, x.2 ∈ (Keel.pier c.y).slab →
    x.2 ∈ (Keel.pier c.y).cold 0.34

end Coupon

variable [Aperture] [Vista] [Bell] [Rider]

class Range : Prop where
  high [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {g : Ensemble} :
    p.OK → g.OK p → g.coupon.Upper Calendar.slow → g.coupon.HighReady Calendar.slow
  low [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {g : Ensemble} :
    p.OK → g.OK p → g.coupon.Lower → g.coupon.LowReady Calendar.slow
  holds [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {g : Ensemble} :
    p.OK → g.OK p → Wallet.Birth p g.coupon.y → g.coupon.pair = false →
    (g.coupon.Upper Calendar.slow → g.coupon.Holds Calendar.slow .upper) ∧
    (g.coupon.Lower → g.coupon.Holds Calendar.slow .lower)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay
