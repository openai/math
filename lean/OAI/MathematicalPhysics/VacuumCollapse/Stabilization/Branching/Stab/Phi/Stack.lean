module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPhiCloth
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.Meter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cusp.Tape
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Phi

open scoped Names

open_stabilization_methods

/-!
# Box conditions including the slots and tape

For period fitting and the seam estimates (Hc, Hf). For high wave estimates
we upgrade from Cloth to Stack, which also supports spatially high estimates
of the residuals after matching to a cusp.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open SmoothBranching.Ultra Set Branching.EAlg SmoothBranching.EAlg
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

local notation "Field" => Ground (Ten ℝ)

variable [Cusp.Engine] {θ : Turf}

/-- Slab profile for the cusp-matching slots. -/
structure Seat (b : Budget) (B : Hy Box) (T : Set ℝ) (τ : HC (Take θ)) : Prop where
  reg : Ev (B.At (τ.tip.Reg τ.cut T))
  law : Ev (B.At (τ.tip.Law T))
  slots : Ev (B.At (τ.tip.QClass 2 T))
  foot : Ev (B.At (τ.Foot T))
  rates : τ.rates ≲g[b, Gauge.ofNorm.box B] 1
  band : τ.slots ≲g[b, (Gauge.ofNorm.cube 2 T).box B] 1
  sleeve : ∃ c : ℝ, Ev (B.At (τ.cut = c)) ∧ Cusp.Sleeve B T c τ.tip

/-- Stationary profile for period fitting with high cusp matching. -/
structure Stack (b : Budget) (B : Hy Box) (p : Hy Props) (τ : HC (Take θ)) :
    Prop extends PulseBoard b B p (2 * θ.S) τ where
  basic : Ev (B.At τ.Basic)
  seat : Seat b B univ τ
  tape : ∃ R : ℝ, 0 < R ∧ τ.tape ≲g[b, (Page.ink (θ.S ^ 4) R).box B] 1

/-- For verifying the ordinary-halo estimates on a Stack, a profile without
power estimates or quantitative bounds. No tape convergence needed. -/
structure Neighbor (τ : Take θ) (σ : Hy (Take θ)) : Prop where
  basic : Ev σ.Basic
  fixed : Ev (σ.P = τ.P ∧ σ.cut = τ.cut ∧ σ.damp = τ.damp)
  keys : Ev (τ.setup.Keys σ.setup)
  wires : σ.setup.wires - τ.setup.wires ≺₀g[Ha.Setup.iso (2 * θ.S)] 1
  low : σ.u - τ.u ≺₀g[Low θ θ.xlo univ] 1
  slots : σ.slots - τ.slots ≺₀g[Gauge.ofNorm.cube 2 univ] 1
  rates : ‖σ.rates - τ.rates‖ ≺₀ 1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Phi
