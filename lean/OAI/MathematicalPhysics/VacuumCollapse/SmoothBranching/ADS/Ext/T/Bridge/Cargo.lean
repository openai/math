module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.Gear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Round.Silver

/-!
# Expansion of reference metrics

In a common belt, in the physical coordinates (before adjusting
the clocks). In every sector the approximation by the naked metric
has the form

  optional hard term + err₁ + err₂,

separating errors according to price **and width**. This lets
the low-order accuracy of the approximation persist through a
large but fixed number of derivatives. The private sectors include
the ring contribution (hard term), for which we also supply here
the exact Atlas rendering.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Glide Silo Ell
open scoped Matrix

variable [Request] [Design] [Block] [Forecast]

def sector [Vista] [Fill.Table] : Fill.Sector → KFieldM
  | none => shadowZ (KV 4) (KMat 4 4) Fill.Table.q
  | some .main => venue .main
  | some (.disk j) => (Gear.screw j).unwind.pull (venue (.disk j))

structure Feather (w p : ℝ) (g : KFieldM) : Prop where
  width : ∀ x ∈ kBelt, Hol g (disc w x)
  price : ∀ x ∈ kBelt, Price p (g x)

variable [Radii.Spec] [Ridge] [RawFamily] [KRespond]

structure Hard (a : Fire) (j : Center) (g : KFieldM) : Prop where
  support {x} : g x ≠ 0 → x ∈ Mer.tube ∧ Luma.Ring (pinpoint j (Mer.project x))
  atlas {p} : p ∈ Atlas.domain →
    (Atlas.chartJac p)ᵀ * g (Atlas.chart p) * Atlas.chartJac p =
      RawVac.fill j (a.δ j) (a.x.hard j) 0 p

def optional (hard : Center → KFieldM) : Fill.Sector → KFieldM
  | some (.disk j) => hard j
  | _ => 0

variable [Loop] [Fleet] [Vista] [Fill.Table] [Gear]

class Cargo where
  hard : Center → KFieldM
  raw (j) : Hard Gear.fire j (hard j)
  tuned : Gear.fire.θ ∈ knobs
  expand (l) :
    ∃ u v, Feather (s 478) (s 569) u ∧ Feather (s 579.75) (s 799) v ∧
      ∀ x, |AxK.srad x - 3| ≤ 0.45 →
        sector l x = Round.naked Gear.fire.θ x + optional hard l x + u x + v x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge
