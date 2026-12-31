module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Round
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Band

open scoped Names

open_stabilization_methods

/-!
# Finite-time variant of `Follow`

For responses to targets at possibly **non-unit** twists. Bounds on fields
are taken on any standard compact time interval.
-/

set_option genSizeOf false
set_option genInjectivity false
set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Set SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

variable {θ : Turf}

section
variable [Cusp.Engine]

/-- Quality at a variation. -/
structure Stint (t : Hy (Take θ)) (R : ℝ) (n : ℕ) (b : Hy (Band θ))
    (pages : Hy (ℤ → Page)) (zone : Hy (Set (V 4))) : Prop where
  per : Ev (b.u.Per univ)
  per_source : Ev (b.source.Per univ)
  box : Ev (Function.support b.page ⊆ Page.box R)
  page (m : ℕ) : b.page ≲g[pulse.poly, Page.gauge m] 1
  source (M : ℝ) : b.source ≺₀g[pulse.poly, Ground.Iso n (Icc (-M) M)] 1
  u (M : ℝ) : b.u ≲g[pulse.poly, Ground.Iso θ.sound (Icc (-M) M)] 1
  slots (M : ℝ) : b.slots ≲g[pulse.poly, Gauge.ofNorm.cube θ.pitch (Icc (-M) M)] 1
  reg : Ev (b.u.Class (θ.sound - 1) univ)
  law : Ev (t.tip.DLaw b.beat univ)
  rem (M : ℝ) : b.drem t pages ≲g[pulse.poly, Ground.Iso n (Icc (-M) M)] 1
  eqn : Ev (EqOn (t.dF b.u).uncurry b.source.uncurry zone)

end

/-- Finite-time variant of `Patch` for the variation. -/
structure PatchStint {θ : Turf} (t : Hy (Take θ)) (n : ℕ) (b c : Hy (Band θ)) : Prop where
  page : Ev (c.page = b.page)
  slots : Ev (c.slots = b.slots)
  tip : Ev (∀ y, ∀ k ≤ Cusp.buffer θ,
    iteratedFDeriv ℝ k c.u.uncurry (t.tip.tip y) =
    iteratedFDeriv ℝ k b.u.uncurry (t.tip.tip y))
  diff (M : ℝ) : c.u - b.u ≲g[pulse.poly, Ground.Iso n (Icc (-M) M)] 1
  source (M : ℝ) : c.source ≺₀g[pulse.poly, Ground.Iso n (Icc (-M) M)] 1
  per : Ev (c.u.Per univ)
  per_source : Ev (c.source.Per univ)
  reg : Ev (c.u.Class (θ.sound - 1) univ)

class StintAPI [Cusp.Engine] : Prop where
  chair_cusp {θ : Turf} {τ : Take θ} {R : ℝ} {n n' : ℕ} {b c : Hy (Band θ)}
    {z : Hy (Set (V 4))}
    (hb : Chair τ R n b z) (hv : θ.Valid) (hp : 0 < τ.P) (h : θ.sound ≤ n') (h' : n' ≤ n)
    (p : Patch (b.take τ) n' b c) :
    Ev ((c.take τ).cusp = (b.take τ).cusp)
  stint_change {θ : Turf} {τ : Take θ} {R : ℝ} {n n' : ℕ} {b c b₁ c₁ : Hy (Band θ)}
    {pages pages' : Hy (ℤ → Page)} {z z₁ z' : Hy (Set (V 4))}
    (hb : Chair τ R n b z) (hb₁ : Stint (b.take τ) R n b₁ pages z₁)
    (hv : θ.Valid) (hp : 0 < τ.P) (h : θ.sound ≤ n') (h' : n' ≤ n)
    (p : Patch (b.take τ) n' b c) (p₁ : PatchStint (b.take τ) n' b₁ c₁) (ht : Ev (pages' = pages))
    (eqn : Ev (EqOn ((c.take τ).dF c₁.u).uncurry c₁.source.uncurry z')) :
    Stint (c.take τ) R n' c₁ pages' z'

export StintAPI (chair_cusp stint_change)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Band
