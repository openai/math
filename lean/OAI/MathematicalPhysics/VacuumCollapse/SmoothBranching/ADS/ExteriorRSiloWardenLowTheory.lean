module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWardenHealthy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OpticK.ORoot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcDefs

/-!
# Metric stability and the future root

Low API. Includes coercivity transfer under cheaper field changes,
and root facts at compact-covector price.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section

noncomputable section

section
namespace Ext
open ZoomCalc
open scoped Matrix
open Ultra
open OpticK (root rootR)

namespace Silo.Warden

class LowTheory : Prop where
  transfer : ∀ [Zoom] {g g' : KMat 4 4}, Healthy g → g'.IsSymm → High 0 (g' - g) → Healthy g'
  healthy : ∀ [Zoom] {c : K} {g : KMat 4 4}, Wholesome c g → 0 < c → Low 0 c → Healthy g
  stable : ∀ [Zoom] {g g' : KMat 4 4},
    Wholesome 1e-6 g → g'.IsSymm → (∀ i j, |g' i j - g i j| ≤ 1e-100) → Wholesome 1e-7 g'
  root_smul : ∀ [Zoom] {g}, Healthy g → ∀ {a : K}, 0 ≤ a → ∀ p, root g (a • p) = a * root g p
  root_quad : ∀ [Zoom] {g}, Healthy g → ∀ p, quadForm g (ktx (-root g p) p) = 0
  root_pos : ∀ [Zoom] {g}, Healthy g → ∀ {p}, p ≠ 0 → 0 < root g p
  root_transverse : ∀ [Zoom] {g}, Healthy g → ∀ {p}, p ≠ 0 → 0 < (g⁻¹ *ᵥ ktx (-root g p) p) 0
  root_exact : ∀ [Zoom] {g}, Healthy g → ∀ {p}, ExactPrice 0 p → ExactPrice 0 (root g p)
  root_transverse_exact : ∀ [Zoom] {g}, Healthy g → ∀ {p}, ExactPrice 0 p →
    ExactPrice 0 ((g⁻¹ *ᵥ ktx (-root g p) p) 0)
  root_lip : ∀ [Zoom] {g}, Healthy g → ∀ {g'}, Healthy g' → ∀ {r : ℝ} {p}, ExactPrice 0 p →
    Price r (g' - g) → Price r (root g' p - root g p)
  arc_root : ∀ [Zoom] {g p}, Arc g → Arc p → (∀ t ∈ delta, Healthy (g t)) →
    (∀ t ∈ delta, ExactPrice 0 (p t)) → Arc (fun t => root (g t) (p t))
  reads_root : ∀ [Zoom] {g}, Healthy g → ∀ {p} {g' : Hy (Mat 4 4)} {p' : Hy (V 3)},
    Reads g g' → Reads p p' → Reads (root g p) (rootR g' p')

end Silo.Warden

open Silo.Warden

alias Healthy.transfer := LowTheory.transfer
alias Wholesome.healthy := LowTheory.healthy
alias Wholesome.stable := LowTheory.stable
alias Healthy.root_smul := LowTheory.root_smul
alias Healthy.root_quad := LowTheory.root_quad
alias Healthy.root_pos := LowTheory.root_pos
alias Healthy.root_transverse := LowTheory.root_transverse
alias Healthy.root_exact := LowTheory.root_exact
alias Healthy.root_transverse_exact := LowTheory.root_transverse_exact
alias Healthy.root_lip := LowTheory.root_lip
alias Healthy.reads_root := LowTheory.reads_root

end Ext
end

alias ZoomCalc.Arc.opticRoot := SmoothBranching.ADS.Ext.Silo.Warden.LowTheory.arc_root

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
