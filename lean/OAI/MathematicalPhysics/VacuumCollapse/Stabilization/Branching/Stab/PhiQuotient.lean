module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take.TakeAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab

/-!
# Secants of the reduced operator, through settings limits

Useful when extracting kernel elements in compactness arguments
(Hc and the verification of Vq). While the tangent fields can
result from weak compactness, we impose convergence in low topology
here, on each bounded time slab. The operator includes damping; the
hypotheses cover the switch through $k^{-1}=0$.
-/

set_option autoImplicit false
public section

open SmoothBranching

open SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg Set Branching.Ground SmoothBranching.Ground
open scoped ENat SmoothBranching.FastInstances

local notation "Field" => Ground (Ten ℝ)

class QuotientAPI [Cusp.Engine] : Prop where
  secant_F {θ : Turf} {τ : Take θ} {σ σ' : Hy (Take θ)} {v : Field} {δ : Hy ℝ}
    (live : τ.Live 100)
    (studio : Ev (Ha.StudioI σ.scene σ.damp σ.k σ.u 100 σ.P))
    (shrink : Ev (σ.scene = σ.setup.shrink))
    (settings : Ha.Setup.Approx 100 τ.setup σ.setup)
    (damp : Ev (σ.damp = τ.damp))
    (freq : σ.k⁻¹ - τ.k⁻¹ ≺₀ 1)
    (same : Ev (σ'.scene = σ.scene ∧ σ'.damp = σ.damp ∧ σ'.k = σ.k))
    (per : Ev (σ.u.Per univ ∧ σ'.u.Per univ))
    (hp : Ev (0 < δ)) (hd : δ ≺₀ 1)
    (hv : v.Per univ) (hv' : (Iso 100 univ).mem v)
    (near : σ.u - τ.u ≺₀g[Iso 100 univ] 1)
    (near' : σ'.u - τ.u ≺₀g[Iso 100 univ] 1)
    (sec : ∀ a b : ℝ, a < b →
      δ⁻¹ • (σ'.u - σ.u) - v ≺₀g[Iso 100 (Icc a b)] 1)
    (t : ℝ) {x : V 3} (hx : x ∈ Ha.ki) :
    ‖δ⁻¹ • (σ'.F t x - σ.F t x) - τ.dF v t x‖ ≺₀ 1

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab
