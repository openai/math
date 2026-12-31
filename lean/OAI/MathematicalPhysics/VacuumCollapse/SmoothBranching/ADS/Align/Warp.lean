module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Blend
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Static.API

/-!
# Warp from the static chart

The centered exterior and its bent cap in SB ADc–ADd need to agree in
the core limit, even though the comparison conventions are different:
a blended EF time `t` in the former vs the double-null convention in
the latter. Here is the map `warpMap` from double-null into the blended
coordinates for a single end (thus for the other end use the reflected clock).

* It identifies `Static`'s bottom with `t = 0`, and Killing time is just
  `t` near that surface. Near scri, it's exactly the EF convention.
* Concretely: from the double-null coordinates, compute retarded time and
  areal inverse radius. This gives a point of the end chart (`warpEnd`),
  including at and through scri. For positive inverse radius, pass to
  Cartesian EF coordinates and then undo the blend.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Set
open scoped ContDiff Matrix Matrix.Norms.Elementwise

def warpEnd (p : V 4) : V 4 :=
  tx (Static.ret 1 (sp p)) ((1 + Far.y p / Static.L 1 p) • dir (sp p))

def warpMap (p : V 4) : V 4 :=
  blendInv (ef (warpEnd p))

lemma warpEnd_time (p : V 4) : warpEnd p 0 = Static.ret 1 (sp p) := rfl

lemma warpEnd_space (p : V 4) :
    sp (warpEnd p) = (1 + Far.y p / Static.L 1 p) • dir (sp p) :=
  sp_tx ..

structure WarpEndFacts (p : V 4) : Prop where
  smooth : ContDiffAt ℝ ∞ warpEnd p
  det : (jacmat warpEnd p).det ≠ 0
  defining : v (warpEnd p) = Far.y p / Static.L 1 p
  direction : dir (sp (warpEnd p)) = dir (sp p)
  small : |v (warpEnd p)| ≤ 0.001
  sign : 0 < v (warpEnd p) ↔ 0 < p 0
  derivative_pos : 0 < pd 0 (v ∘ warpEnd) p
  metric : Static.h 1 p = Static.L 1 p ^ 2 • Coord.pullback warpEnd schwEnd p

structure WarpMapFacts (p : V 4) : Prop where
  smooth : ContDiffAt ℝ ∞ warpMap p
  det : (jacmat warpMap p).det ≠ 0
  blend : efBlend 1 (warpMap p) = ef (warpEnd p)
  cone : p 0 ≤ 1/10 → warpMap p = ef (warpEnd p)
  large : 15000 < rad (sp (warpMap p))
  direction : dir (sp (warpMap p)) = dir (sp p)
  time_bound : |warpMap p 0| ≤ 10 * rad (sp (warpMap p))
  ahead : p 0 ≤ Static.F 1 (sp p) →
    0 ≤ warpMap p 0 ∧ rad (sp p) ≤ rad (sp (warpMap p))
  derivative_neg : jacmat warpMap p 0 0 < 0
  metric : Coord.pullback warpMap seedStatic p = Far.phys (Static.h 1) p

class WarpAPI : Prop where
  seedStatic_iso {p : V 4} (hp : 9000 < rad (sp p)) (ht : |p 0| < rad (sp p) / 10) :
    seedStatic p = Static.iso 1 p

  end_facts {p : V 4} (hp : Static.Zone 1 p) : WarpEndFacts p
  end_injective : InjOn warpEnd {p | Static.Zone 1 p}

  map_facts {p : V 4} (hp : Static.Zone 1 p) (ht : 0 < p 0) : WarpMapFacts p
  map_injective : InjOn warpMap {p | Static.Zone 1 p ∧ 0 < p 0}
  map_bottom {x : V 3} (hx : Static.Outer 1 x) :
    warpMap (Static.bottom 1 x) = tx 0 x
  map_radial {p q : V 4} (hp : Static.Zone 1 p) (ht : 0 < p 0)
    (he : p 0 = q 0) (hr : rad (sp p) = rad (sp q)) :
    warpMap p 0 = warpMap q 0 ∧ rad (sp (warpMap p)) = rad (sp (warpMap q))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align
