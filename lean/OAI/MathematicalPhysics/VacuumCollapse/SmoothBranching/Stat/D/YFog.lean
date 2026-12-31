module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.DCloseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Core

/-!
# Auxiliary low-frequency estimate for macro forcing
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D

set_option autoImplicit false

public section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Render Cyl Render.Gas
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped Render.ModuleShortcut

local notation "N" => Freq.N

class FogAPI : Prop where
  low [Freq] [Later] {ag δ : ℝ} {B : Hy ℝ} {d : Hy Core} {p : Hy Parts} :
    GoodAg ag → GoodDelta ag δ → Allowed d δ B p →
    (∀ j : ℕ, stressSeed d.1 ≲g[subpow, cdGauge j] 1) →
    (∀ j : ℕ, ∀ (e : Hy Seed) (A : Hy ℝ), Ev ((srcG 1 8).mem e) →
      (e ≲g[subpow, srcG 1 (j+3)] A) → dStressSeed d.1 e ≲g[subpow, cdGauge j] A) →
    CLow N (fog N ag d p)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D
