module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.APIChamber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Kerr.ExteriorEllKerr

/-!
# Stationary end comparisons: raw data

A lantern is an asymptotically flat stationary vacuum metric, with a
clock parameter for the logarithmic radial delay, admitting a particularly
simple null end chart. We need both time directions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Ultra
open scoped ContDiff
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open Align Seed.Chamber

/-- Map from the EF clock (which runs to the future or to the past),
to the exterior stationary clock. The EF clock is retarded for the time
direction in question. -/
def Lantern.castTime (μ : ℝ) (future : Bool) (p : V 4) : V 4 :=
  tx (if future then p 0 + massDelay μ (Ax.srad p)
    else -p 0 - massDelay μ (Ax.srad p)) (sp p)

structure Lantern where
  mass : ℝ
  g : Field
  compact : Bool → Field
  W : Bool → V 4 → T4 4

namespace Lantern

def ef (L : Lantern) (future : Bool) : Field :=
  Coord.pullback (castTime L.mass future) L.g

/-- Domain in the native Cartesian coordinates. -/
def here (p : V 4) : Prop := 4.19 ≤ Ax.srad p

/-- Domain in the reciprocal chart. -/
def there (z : V 4) : Prop := |v z| ≤ 0.0001

structure Good (L : Lantern) : Prop where
  vac (p) : here p → Vacuum 0 L.g p
  toric (p) : here p → Ax.ToricAt L.g p
  vac_ef (o p) : here p → Vacuum 0 (L.ef o) p
  toric_ef (o p) : here p → Ax.ToricAt (L.ef o) p
  valid (o z) : there z → EndValid (L.compact o) (L.W o) z
  time (o z) : there z → Ax.StationaryAt (L.compact o) z
  match_end (o z) : there z → 0 < v z → L.compact o z = scriPull (L.ef o) z

/-- Far version of Kerr. Must still be identical to Boyer–Lindquist
on the inner portion. -/
structure Reference (a : ℝ) (L : Lantern) : Prop where
  mass : L.mass = 1
  near (p : V 4) : Ax.srad p ∈ Set.Icc 4.19 4.5 → L.g p = Kerr.bl a p

/-- Closeness of the reference to Schwarzschild. -/
structure NearModel (b : Budget) (A : Hy ℝ) (L : Hy Lantern) : Prop where
  ef (o : Bool) (p : Hy (V 4)) : Ev (here p) →
    AllJetAt b A (L.ef o - schw) p
  compact (o : Bool) (z : Hy (V 4)) : Ev (there z) →
    AllJetAt b A (L.compact o - schwEnd) z

/-- Closeness of two stationary lanterns. -/
structure Near (b : Budget) (C : Hy ℝ) (L J : Hy Lantern) : Prop where
  mass : L.mass - J.mass ≲[b] C
  ef (o : Bool) (p : Hy (V 4)) : Ev (here p) →
    AllJetAt b C (L.ef o - J.ef o) p
  compact (o : Bool) (z : Hy (V 4)) : Ev (there z) →
    AllJetAt b C (L.compact o - J.compact o) z

end Lantern

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell
