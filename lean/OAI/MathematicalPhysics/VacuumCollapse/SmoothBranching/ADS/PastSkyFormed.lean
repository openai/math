module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorGeoDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.HeadlineBase

/-!
# Formation and completeness

Conditions in the visible collapse theorem, on the reference
black-hole side. To be combined with the early-time estimates; these
include visibility of the whole initial slice.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section

open Set
open scoped ContDiff Matrix

/-- A strictly future trapped sphere: the first form is positive definite,
and both expansions are negative. We require negativity of the trace of
the second form for every nonzero future causal normal (in particular,
the null normals). Here `f` is understood to take values where `g`
is regular. -/
structure TrappedSphere {M : Mfd 4} (g : Lor M) (f : sph 2 → M) : Prop where
  smooth : Cd (sph 2) M ∞ f
  injective : Function.Injective f
  spacelike : ∀ x, (g.first (sph 2) f x).PosDef
  trapped (x : sph 2) (v : V 4) :
    (jac (sph 2) M f x)ᵀ *ᵥ (g.mat (f x) *ᵥ v) = 0 → v ≠ 0 → g.causal (f x) v →
      ((g.first (sph 2) f x)⁻¹ * g.second (sph 2) f x v).trace < 0

structure Formed (X : Universe) : Prop where
  /-- The future wall is complete in cylinder time. -/
  wall : X.W.dom X.future = {q : cyl | 0 ≤ q.1}
  /-- Trapped sphere in the interior of the black hole,
  i.e. not even in the closure of points that can signal the wall. -/
  trapped : ∃ f, TrappedSphere X.g f ∧
    range f ⊆ X.phys ∩ (X.future \ closure X.visible)
  /-- Any causal geodesic in the physical spacetime which, on its whole
  future life interval, stays in the closed exterior is future complete. -/
  complete (p : Tangent X.M) (hm : p.base ∈ X.phys) (hp : X.g.IsCausal p)
      (hs : MapsTo (X.g.pos X.phys p) (X.g.life X.phys p ∩ Ici 0) (closure X.visible)) :
    Ici 0 ⊆ X.g.life X.phys p

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
