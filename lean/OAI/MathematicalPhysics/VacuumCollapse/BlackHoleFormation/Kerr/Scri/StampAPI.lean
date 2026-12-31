module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.Backdrop
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Sky
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.PhysicalFinale

/-!
# Full-face Bondi marking contract

Concatenate an early metric satisfying far-end estimates with an
exterior from Kerr stability; equality near each boundary point suffices.
Then the full scri cylinder admits a round marking with infinite affine
range in both directions. The caller may then restrict to cuts.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri

set_option autoImplicit false

noncomputable section
open SmoothBranching
open scoped Extensions.Matrix

open Set
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open Filter Physical
open scoped Topology

structure Stampable (g : V 4 → Mat 4 4) : Prop where
  air : Air 6 100 g univ
  signature (z) : x z = 0 → ∀ᶠ w in 𝓝 z, Lorentz (g w)
  stamps {R : ℝ} (h : Lor (flat 4)) :
    0 < R → h.mat = g → ∃ s : Stamps, s.Valid R h

class StampAPI : Prop where
  mark :
    ∃ D₀ : ℝ, ∀ᶠ d in Backdrop.general, ∀ (D T : ℝ) (f g : V 4 → Mat 4 4),
      D₀ ≤ D → 0 < T → SkyClose 10 D T f →
      (∀ z, x z = 0 → z 0 ≤ 0 → g =ᶠ[𝓝 z] extend f) →
      (∀ z, x z = 0 → 0 ≤ z 0 → g =ᶠ[𝓝 z] d.cyl.g) →
      Stampable g

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri
