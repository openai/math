module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Wave.Seam

/-!
# Archiving the gauge

A criterion on the raw side; it expresses **existence** of some
good gauge for normalizing a plate through the core and near the
ridge. Thus there is no need to even add storage fields to the plate
for the gauge! Nor do we commit the incoming solution to continue
using the same gauge.

This file specifies the capsule contract; two directions:

* How finding good gauge at this year's scale, with the prescribed
  jet and symmetry after deposit, lets us archive for the next year.
* How reading lets us assume good gauge going into a year.

Here the latter's strength is carefully less than what we achieve
outgoing. We navigate a number of closure issues; one is erosion of
the domain, another is retaining exact axial conditions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc Set

variable [Request] [Design] [Forecast]

/-- The checkpoint fields used here besides parameter data. -/
structure Slide where
  y : Almanac ℝ
  peak : ℝ
  H : Plate.Fn ℝ
  m : Plate.Fn ℝ

variable [Block]

class Capsule [Request] [Design] [Forecast] [Block] where
  check : UIdx → Slide → Prop

variable [Bell] [AlmanacTables] [Harbor.Morn] [Harbor.Shed] [Harbor.Legacy]

namespace Wave

variable [Zoom] (a : Wave)

/-- A snapshot and working conditions (plate's energy `H`, marker
`m`). -/
structure Snapshot (h : Hall K) (H m : Plate.Fn K) (s : Hy Slide) : Prop where
  valid : a.Valid
  aged : a.y.age ≠ 0
  frame : a.Frame h
  offer : a.Offered (a.graph fun _ => H)
  time : Plate.Time a.y.time.inherited m
  link : a.y.toAlmanac.Link s.y
  peak : Reads a.peak s.peak
  graph : ModelsOn H s.H Plate.band
  mask : ModelsOn m s.m Plate.band

/-- Keep the release and return among step diagnostics. -/
def Log (h : Hall K) (p : Plate.Fn K) (m : Plate.Fn K) : Prop :=
  ∃ H G b patch C r k, p = (H + G : Plate.Family K) 0 ∧
    a.Release patch (a.graph H) C r k ∧
    a.Return h H b C r G m

/-- Extracted guarantee. -/
structure Memory (H m : Plate.Fn K) (C : Gauge) (r : Note) : Prop where
  book : a.Book (a.graph fun _ => H) C r (a.w 10) a.E a.y.X⁻¹
  top : ∀ x ∈ slab a.core, 0.2407 ≤ x.c → C x = 0 ∧ r x = 0
  marked : ∀ x ∈ slab a.core, x.c ∈ a.axis →
    ∀ θ, m (Plate.rot θ (a.point (C.source (x,0)))) ≤ 0.01

def roll (z : Slip) : Wave := ⟨a.p,a.z,z,a.peak⟩

end Wave

class CapsuleTheory [Capsule] : Prop where
  read [Zoom] {a : Wave} {h H m} {s : Hy Slide} : a.Snapshot h H m s → Ev (Capsule.check a.p.world s) →
    ∃ C r, a.Memory H m C r
  save [Zoom] {a : Wave} {z h H m} {s : Hy Slide} {p} : a.Valid → (a.roll z).Snapshot h H m s →
    a.Log h p m →
    (∀ x ∈ Plate.slit, 85/1000 ≤ h.R x.1 → H x = p x) →
    Ev (Capsule.check a.p.world s)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky
