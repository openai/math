module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APITrim
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APILens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ray.Base

/-!
# Rays to the marker

The core propagation of rays and the null sheet to the exit marker:
ADd3, ADl1, ADl3 (compact part). The Lens conditions are only asked
in the reference model. Geodesics hitting the track are perturbed.
For the fold we also perturb an optical function and carry a sheet
from an exactly specified moving section, obtaining strong convergence
of the marker cuts in marker coordinates. Notice the stopped solutions
need not themselves be defined up to scri to have these properties.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra
open scoped ContDiff

structure RaySet (m : Model) (s j : ℕ∞ω) (d : Bend) (ρ a δ : ℝ) (z : Depth)
    (f : Hy Rig) (μ : Hy ℝ) (X : Hy (V 4 → V 4)) (L : Hy (Set (V 4))) : Prop where
  valid : m.Valid s
  bend : d.Ok m
  low : 32 ≤ j
  le : j ≤ s
  ρ_pos : 0 < ρ
  a_pos : 0 < a
  δ_pos : 0 < δ
  μ_pos : Ev (0 < μ)
  through : Extended m s ρ f
  pier : Pier m j ρ a z f X
  tends : PierTends m j a z X
  stop : Ev (Stopped m d s ρ δ z.R f μ X L)

class CoreRayAPI : Prop where
  quiet {m s j d ρ a δ z} {f : Hy Rig} {μ : Hy ℝ} {X : Hy (V 4 → V 4)}
      {L : Hy (Set (V 4))} {c}
      (ready : RaySet m s j d ρ a δ z f μ X L) (lens : QuietLens m c) :
    ∃ C : ℝ, Ev (Ray.Feed (f.wall μ) L (tx 0) {x | rad x ≤ 1/5}
      (X ∘ Ray.seam (2 * z.R) 1) {p ∈ Ray.cap c C |
        rad (sp (Ray.seam (2 * z.R) 1 p.1)) < d.cut z.R})
  fold {m s j d ρ a δ z} {f : Hy Rig} {μ : Hy ℝ} {X : Hy (V 4 → V 4)}
      {L : Hy (Set (V 4))} {sec last}
      (ready : RaySet m s j d ρ a δ z f μ X L) (lens : FoldLens m s sec last)
      (gap : ∀ θ, last θ + 2 * δ ≤ m.late θ.1)
      {k : ℕ} (low : 32 ≤ k) (high : (k : ℕ∞ω) + 32 ≤ j)
      {secA : Hy (sph 2 → ℝ)} (entry : Ray.CutTends (k + 32) secA sec) :
    ∃ cut : Hy (sph 2 → ℝ), Ray.CutTends k cut last ∧
      Ev (Ray.OnCut (2 * z.R) 1 cut {p | rad (sp p) < d.cut z.R} ∧
        Ray.Sail (f.wall μ) L k (tx 0 ∘ Ray.shell) (-secA) (X ∘ Ray.seam (2 * z.R) 1) cut)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit
