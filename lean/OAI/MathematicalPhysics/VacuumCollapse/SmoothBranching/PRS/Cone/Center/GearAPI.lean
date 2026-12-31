module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Center.Dock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Shell.Interface
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.ClipAPI

/-!
# Gear for the vacuum solve attached to a station

The combined interface, at ordinary scales. Cf. PRS I.G; here
the vacuum system over the entire interior is handled using
weighted variables.

The input is at a continuously self-similar gas anchor with
`WeightedDense` and `Stage`; also required is a `Haven` for
the core, so gas response there can be analyzed via an auxiliary
background satisfying damping conditions.

* Selection of system and weight, with availability of
  quantitative parametrix (`Outlet`).
* Transfer from nonlinear solve with secants (`Prospect`) to
  a vacuum core attached as in `Dock`.

The selected gauge block is weighted canonical, but not necessarily
using the *same* weight as in the solve.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Center

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Stat Stat.D Render Cyl Carve Shell
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

structure Gear (l budget k height : ℕ) (y : Seed) (r : ℝ) (d : Core) (Ω : Weight)
    (op : Op) (ε : ℝ) : Prop where
  seed : d.1 = y
  stress : d.stress = 0
  canon : ∃ R : ℝ, ∀ x, R ≤ rad x → d.block x = canonical y.1 x
  solo : Calendar.Solo l d
  hatch : HatchOp d Ω r op
  local_gas : GasLocal d.1
  outlet : Outlet op (Calendar.one l d)
  pos : 0 < ε
  arrive ⦃k' h v δ m A⦄ : height ≤ k' → Prospect k' d Ω h v →
    cdGauge 0 h δ → cdGauge 1 h m → δ ≤ ε → δ*m ≤ ε →
    Fade0 (d.g + Ω.val • h - A) → (cdGauge 50).mem A →
    (∃ p, 0 < p ∧ Echo p A ∧ Damping.Damped coreLevel A) →
    Dock budget k A

class GearAPI : Prop where
  gear (k : ℕ) : ∃ (cost : ℕ → ℕ) (height : ℕ),
    ∀ (budget : ℕ) {n l} {y yR f : Seed} {gL r B R},
      cost l ≤ n → coreLevel ≤ l → IsCSS yR → Damping.Gentle n yR.1 →
      (seedC (gasMode 2) n).mem yR → stressOp yR = 0 →
      (∀ σ : ℝ, 0 ≤ σ → WeightedDense σ yR) →
      Stage n y yR gL → Haven n n y f → Shoal B R y f →
      0 < r → (∀ x : V 4, rad x ≤ 2*r → radius B x ≤ R/2) →
      ∃ d Ω op ε, Gear l budget k height y r d Ω op ε

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Center
