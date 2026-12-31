module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Regular

/-!
# The meridian frame in Cartesian coordinates

Carrying over the adapted null frame (`frame`) from pocket coordinates
for chamber momentum tests.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide
open scoped Matrix
variable [Zoom]

def mer (b : Ann K) (u : KV 4) (neg : Bool) : Mat K :=
  (b.pocketUnit⁻¹ • T.Glide.jac b.pocketChart u) * frame (b.gPocket u) neg

namespace Mer

def signs : Mat K := Matrix.diagonal ![-1,-1,-1,1]

structure Staff (b : Ann K) (u : KV 4) (neg : Bool) : Prop where
  basis : (mer b u neg)ᵀ * b.gCart (b.pocketChart u) * mer b u neg = Meridian.nullGram
  g_inv : (b.gCart (b.pocketChart u))⁻¹ = mer b u neg * Meridian.nullGram * (mer b u neg)ᵀ
  det : (mer b u neg).det ≠ 0
  price : Price 0 (mer b u neg)
  price_inv : Price 0 (b.gCart (b.pocketChart u)) → Price 0 (mer b u neg)⁻¹
  time : 1 ≤ mer b u neg 0 0
  axis : (mer b u neg).col 2 = ((3 * K.sqrt (b.gPocket u 1 1))⁻¹) • AxK.axis (b.pocketChart u)
  depth : difZ b.level (b.pocketChart u) ((mer b u neg).col 0) = 0
  deck {u'} : u' ∈ b.pocketBand → b.pocketChart u = b.pocketChart u' →
    mer b u neg = mer b u' neg
  slide (t z) : mer b (slide t z u) neg = AxK.rotM (z * b.pocketUnit / 3) * mer b u neg
  flip : mer b (T.Glide.flip u) neg = AxK.revM * mer b u neg * signs

abbrev N (b : Ann K) (u : KV 4) : Mat K :=
  b.pocketUnit⁻¹ • T.Glide.jac b.pocketChart u

structure Bars (b : Ann K) (u : KV 4) : Prop where
  basis : (N b u)ᵀ * b.gCart (b.pocketChart u) * N b u = b.gPocket u
  price : Price 0 (N b u)
  time : (N b u) 0 = Pi.single 0 b.red
  col_time : (N b u).col 0 = Pi.single 0 b.red
  deck {u'} : u' ∈ b.pocketBand → b.pocketChart u = b.pocketChart u' → N b u = N b u'
  slide (t z) : N b (slide t z u) = AxK.rotM (z * b.pocketUnit / 3) * N b u
  flip : N b (T.Glide.flip u) = AxK.revM * N b u * Matrix.diagonal ![-1,-1,1,-1]
  depth (v : KV 4) :
    difZ b.level (b.pocketChart u) ((N b u) *ᵥ v) = b.pocketUnit⁻¹ * v 2

structure Line (b : Ann K) (w : ℝ) : Prop where
  staff {u} : u ∈ b.pocketBand → ∀ neg, Staff b u neg
  hol {u} : u ∈ b.pocketBand → ∀ neg,
    Hol (fun v => mer b v neg) (disc (1000*w) u ∩ b.pocketBand)
  lifts {S} : WideZ S → S ⊆ b.pocketBand → ∀ neg, LiftsOn (fun v => mer b v neg) S
  bars {u} : u ∈ b.pocketBand → Bars b u
  hol_N {u} : u ∈ b.pocketBand → Hol (N b) (disc (5*w) u)
  lifts_N {S} : WideZ S → S ⊆ b.pocketBand → LiftsOn (N b) S
end Mer

class StaffTheory : Prop where
  line [Zoom] {b : Ann K} {w} (h : b.Regular w) : Mer.Line b w

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo
