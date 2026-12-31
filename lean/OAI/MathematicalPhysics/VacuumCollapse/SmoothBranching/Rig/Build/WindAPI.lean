module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteAssets
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigMCorePlacement

/-!
# Focus reading and winding

See Ap2.4 and Ap3. A **radiant** pair of flashes ensures a short actual
winding interval when the metric reading succeeds. We can choose their
directions inside any open patch of sky.

Unlike the growth bounds for executing a placement, this implication uses
just the ordinary ultralimit.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Build

set_option autoImplicit false

@[expose] public section
noncomputable section

open Cal Cyl Placement Ultra Set Filter
open scoped Topology Matrix Matrix.Norms.Elementwise

/-- Along a strongly converging background, we consider a further perturbation
at scale r giving the focus reading; red moves negligibly at that scale. -/
structure WindTest [SiteCore] (c₁ c₂ : Flash) (φ : Farm) (s₀ : Shell)
    (s T : Hy Shell) (v₀ : Vertex) (v : Hy Vertex) (b r L : Hy ℝ) : Prop where
  base : Header φ 0.197 s₀
  tends : TendsCOn (2 : ℕ) uf (fun i => (@s i).g) s₀.g X
  curve : TendsCOn (1 : ℕ) uf (fun i => (@s i).red) s₀.red univ
  goal : Ev (Header φ 0.197 T)
  frame : v₀.Good (met s₀.g)
  center : v₀.x = ofI (s₀.redPoint 0)
  centered : Ev (v.x = ofI (s.redPoint 0))
  near : Near (𝓝 v₀) v
  shrink : Near (𝓝[>] 0) r
  accuracy : Near (𝓝 0) b
  window : Near atTop L
  red (τ : Hy ℝ) : Near (𝓝 0) (r⁻¹ • (T.red τ - s.red τ))
  read : Ev (∀ z, ‖z‖ ≤ L →
    jnorm 2 (Optic.inFrame r v (T.g - s.g) -
      (r ^ (1.468 : ℝ)) • (c₁.wave + c₂.wave)) z ≤ b * r ^ (1.468 : ℝ))

structure Radiant (c₁ c₂ : Flash) : Prop where
  good₁ : c₁.Good
  good₂ : c₂.Good
  effect [SiteCore] [HeaderFace] {φ : Farm} {s₀ : Shell}
      {s T : Hy Shell} {v₀ : Vertex} {v : Hy Vertex} {b r L : Hy ℝ} :
    WindTest c₁ c₂ φ s₀ s T v₀ v b r L → Ev T.Winds

class WindAPI : Prop where
  radiant (U : Set (V 3)) : IsOpen U → (∃ n ∈ U, rad n = 1) →
    ∃ c₁ c₂ : Flash, dir c₁.ξ ∈ U ∧ dir c₂.ξ ∈ U ∧ Radiant c₁ c₂

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Build
