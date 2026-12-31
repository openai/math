module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.EGain.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MergerScene
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.HorizonSheet

/-!
# Choosing a long block for frequency accounting

`GoodStride` records limiting station properties at stride `Stride.T`.
On a periodic sheet it suffices to have normal and tangential
contraction at the sink over long blocks. Together they give contraction
of the full projective phase derivative, for long enough stride.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.EGain

set_option autoImplicit false

@[expose] public section

open Filter Geometry Geometry.Sheet
open BaseStation (P e)

class GoodStride [BaseStation] [ECore] [SceneData] [Stride] : Prop where
  station (r : ℝ) :
    Station (SceneData.s.model r) e Stride.T SceneData.χ

class GoodBase [BaseStation] [ECore] [SceneData] : Prop where
  stride : ∀ᶠ n : ℕ in atTop, ∀ [Stride], Stride.reps = n → GoodStride

class StrideAPI : Prop where
  good_base [BaseStation] [ECore] [SceneData] (h : Sheet) (q : ℝ → V 3)
    (valid : h.Valid e) (periodic : h.Periodic e P)
    (agree : ∀ t x, rad x = 1 → ECore.Γ.r (t, x) = h.r t x)
    (facing : ∀ x, rad x = 1 → 0 < h.facing 0 x)
    (orbit : h.Orbit e q)
    (period : Function.Periodic q P) (sink : SceneData.sink = q 0)
    (src : rad SceneData.src = 1)
    (rate : SceneData.χ = -Real.log (h.m e 0 (q 0) P) / P)
    (dm : DecayAt 1 (h.m e) q)
    (dma : DecayAt 1 (h.m e * h.a e) q)
    (db : DecayAt 1 (h.b e) q) :
    GoodBase

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.EGain
