module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Phase.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Far
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced.ReducedAPI

/-!
# Nonfocus phase-shift criterion at a regular site

This interface takes regular WKB estimates as input, at points on
the spine of a ray lane. (Off the spine the potential will already be
bounded.) The output certifies a neighborhood where we may use the
phase-shift construction. See Hm.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Phase

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra EAlg WJ GlobalK
open scoped Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-- Build the nonfocus certificate from a regular profile. -/
class RegularAPI : Prop where
  light {K : Key} (hK : K.Core)
      {p : Hy (V 4 → Reduced.Param)} {u : Hy Next.TenField}
      {r : Hy Next.Rep} {y : V 4} (hy : y ∈ K.zone) (hs : y ∈ Far.spine K)
      (h : Far.Regular K Reduced.qform p u r y)
      {P : Hy (Coeff SymIx)}
      (hp : ∀ x : Hy (V 4), Near (𝓝 y) x → ‖p x‖ ≲ 1)
      (he : ∀ x : Hy (V 4), Near (𝓝 y) x →
        Ev (P x = Reduced.form.lin (p x, j2 u x)))
      (hb : ∀ x : Hy (V 4), Near (𝓝 y) x → Substrate P x) :
    ∃ z : Hy (Glass SymIx), ∀ x : Hy (V 4), Near (𝓝 y) x → Lit K.ω P z x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Phase
