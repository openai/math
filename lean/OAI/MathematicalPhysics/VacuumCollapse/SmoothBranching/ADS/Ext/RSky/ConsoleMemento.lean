module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.HitTrack
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.MoonMemorial

/-!
# Issuing the memorial

Given a high book plus a separate cap estimate for the same graph,
we can turn this into a single canonical transformation witnessing
the memorial near the photon sphere, at passive phase zero.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

variable [Request] [Design] [Forecast] [Block] [Bell] [AlmanacTables]
variable [Harbor.Morn] [Harbor.Shed] [Harbor.Legacy]

namespace Wave

/-- Cap overlapping the region where we still have the mixed book. -/
def capJet [Zoom] (a : Wave) (P : Plate K) : Prop :=
  ∀ z ∈ memorialBand a.p, 0.2407 ≤ z.c → z.foot = z →
    ∀ v, Cart.size v ≤ 1 → Price (a.E/8) (difZ (lensError P a.p.lens) z v)

end Wave

class MementoTheory : Prop where
  issue [Zoom] (a : Wave) (ha : a.Valid) (P : Plate K) (H : Plate.Family K)
      (he : H 0 = P.H)
      (hc : Plate.Conic P.H)
      (hn : ∀ z ∈ a.tube, a.point z ∈ Plate.band)
      (hg : a.Offered (a.graph H))
      {C r} (hb : a.Book (a.graph H) C r (a.w 10) a.E a.y.X⁻¹)
      (ht : ∀ x ∈ slab a.core, 0.2407 ≤ x.c → C x = 0 ∧ r x = 0)
      (hj : a.capJet P) :
    ∃ b, Memorial a.p P (a.E/16) b

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky
