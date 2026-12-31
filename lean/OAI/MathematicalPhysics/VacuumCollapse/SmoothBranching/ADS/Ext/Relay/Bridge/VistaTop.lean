module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Gauge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.DrapeVeil
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wax.RangeSeal

/-!
# Near a bridge-top

Around a high contact involving a bridge or mate slot we want a simple
description of the chart. This will let us prove sharper movement and
equatorial incidence tests. The depth rally is read off in launch labels.

Contracts `Hill`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.VistaTop

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc

open Zinc Room Silo Stage

variable [Request] [Design] [Forecast] [Block] [Grain]

section

variable [Zoom]

def lap (i : Track) (q : KV 4) : K := K.real (plate i).start + q 3

structure Outlook (i : Track) (q : KV 4) : Prop where
  gap : |q 2 - K.real (board.hi i)| ≤ p^12
  endpt : |lap i q| ≤ 0.69
  left : i ≠ 0 → 0.568 ≤ lap i q

/-- Slightly larger outlook. -/
structure Porch (i : Track) (q : KV 4) : Prop where
  gap : |q 2 - K.real (board.hi i)| ≤ 2*p^12
  endpt : |lap i q| ≤ 0.7
  left : i ≠ 0 → 0.566 ≤ lap i q

def high [Peaks] (b : Brochure) (x : Pin) : Prop :=
  Zinc.peak x.2 - 2*p^30 ≤ b.hall.R x.2

variable [Peaks] [Tube] [Screen] [PiecerAll] [Iron]

def sensor (b : Brochure) (v : K) (q : KV 4) : K :=
  min 30 (max (-70) (topD 0 b v q / topE 0 b v q - 50))

def pose (i : Track) (b : Brochure) (x : Pin) : Prop :=
  ∃ e q, Outlook i q ∧ pin i b e x.1 q = x

structure Blue (i : Track) (b : Brochure) : Prop where
  high (e v q) : 0 < (veil i b e v).P 42 q → high b (pin i b e v q) → Outlook i q
  paint (e v q) : Porch i q → ∀ α ∈ Set.Icc (41:ℝ) 44,
    (veil i b e v).G α q = 1 ∧
    (veil i b e v).L α q = Thimble.sig (10 * (topD i b v q / topE i b v q - K.real α))
  dial (e v q) : Porch i q →
    (veil i b e v).dial q = Thimble.sig (0.5 + q 3 / b.hall.d ^ s 270.5)

/-- Equatorial sensor and the two ends of an integration walk. -/
structure Pair (c : Coupon) : Prop where
  high (d x) : -60 ≤ value c (idx 0) d false x → high (c.day d) x → pose 0 (c.day d) x
  sensor (d e v q) :
    (Porch 0 q ∨ (q 2 ∈ Set.Icc 0.085 0.245 ∧ |q 3| ≤ 0.001)) →
      value c (idx 0) d false (pin 0 (c.day d) e v q) = sensor (c.day d) v q
  swing {w} : Zinc.Step c (idx 0) w → w.swing →
    let b := c.day w.day
    ∃ e q r, pin 0 b e w.v q = w.trace 0 ∧ pin 0 b e w.v r = w.trace w.length ∧
      0 < (veil 0 b e w.v).P 42 q ∧ 0 < (veil 0 b e w.v).P 42 r ∧
      r = Function.update q 3 (r 3) ∧
      ((q 3 ≤ r 3 ∧ 0 < (veil 0 b e w.v).dial q) ∨
        (r 3 ≤ q 3 ∧ (veil 0 b e w.v).dial q < 1))

structure Look (i : Track) (c : Coupon) (Q : Query) (f : Reply) : Prop where
  pose (d) : pose i (c.day d) Q.x
  depth (d e v q) : Porch i q →
    f.D d (pin i (c.day d) e v q) = topD i (c.day d) v q ∧
    f.E d (pin i (c.day d) e v q) = topE i (c.day d) v q
  glimpse (d e v q P) : Porch i q →
    let x := pin i (c.day d) e v q
    let g := Wax.glimpse c (idx i) P d x
    g.eye x.2 = (if topPanel (role i) = some P
      then min 1 (max 0 (2 - |topD i (c.day d) v q| / p^20))
      else 0) ∧
    (0.3 ≤ g.eye x.2 → g.depth x.2 = f.D d x ∧ g.retreat x.2 = f.E d x)
  normal (d P) : 0.3 ≤ Wax.eye c (idx i) P d Q.x →
    ∀ j,
      (Wax.glimpse c (idx i) P d Q.x).normal Q.x.2 j =
        Wax.drate (f.D d) Q.x (Pi.single j 1) / Wax.drate (f.D d) Q.x (Zones.ray Q.x.2) ∧
      |(Wax.glimpse c (idx i) P d Q.x).normal Q.x.2 j - Zones.ray Q.x.2 j| ≤ 1 / 10^18

structure View (c : Coupon) : Prop where
  blue (i d) : Blue i (c.day d)
  pair : Pair c
  look (i Q) : Due c Q (idx i) → Q.high → Top c.y.hall Q →
    Look i c Q (reply c (idx i) Q)
  lid (i) : Wax.Lid c (idx i)

end

variable [Peaks] [Aperture] [Vista] [Bell] [Rider] [Tube] [Screen] [PiecerAll] [Iron]

class Hill : Prop where
  view [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {g : Ensemble} :
    p.OK → g.OK p → View g.coupon

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.VistaTop
