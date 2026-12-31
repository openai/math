module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Static.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Spec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalSkyFarStrong
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends

/-!
# Upgrading Wide regularity: statement

See CLK W5, especially W5c–e. In addition to a Wide solution, we
suppose we have a regular two-parameter model. When a large length
scale R is used the parameters are 1/R and log(R)/R; the latter
allows for tortoise shifts.

The model gives the leading behavior of the gate data as evaluated
on such scales. In the interior of the far strip, we ask only for
local physical witnesses to the model, not that they all come from
one spacetime.

`WinAPI` says that in this situation we have the improved second
derivative estimate through the whole range of cuts. The gate
depth can be chosen before knowing anything about the model. There
is no hypothesis of uniform smallness wrt the stronger weight.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

sb_fix_matrix
open Set Filter Topology
open scoped Matrix Matrix.Norms.Elementwise ContDiff

namespace Model

/-- Family of conformal metrics, with two scale parameters. -/
abbrev Form := ℝ × ℝ → V 4 → Mat 4 4

def par (R : ℝ) : ℝ × ℝ := (R⁻¹, R⁻¹ * Real.log R)

def rescale (R : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (R⁻¹ * p.1, R⁻¹ * (p.2 + p.1 * Real.log R))

structure Regular (F : Form) : Prop where
  cd {x : V 4} : sp x ≠ 0 → x 0 ∈ Ico 0 1 →
    ContDiffAt ℝ 100 (Function.uncurry F) (0, x)
  flat {x : V 4} : sp x ≠ 0 → x 0 ∈ Ioo 0 1 →
    F 0 x = Static.h 0 x
  scale {x : V 4} {R : ℝ} : sp x ≠ 0 → x 0 ∈ Ioo 0 1 → 0 < R →
    ∀ᶠ px : (ℝ × ℝ) × V 4 in 𝓝 (0, x),
      Coord.pullback (Static.dil R) (F px.1) px.2 = F (rescale R px.1) px.2

def FitsAt (F : Form) (w : ℝ → V 4 → Mat 4 4) (x : V 4) : Prop :=
  TendsCAt 100 atTop
    (fun R => (R * √R) • (w R - F (par R))) 0 x

/-- Existence of vacuum witnesses in DN gauge near interior points. -/
def Tests (F : Form) : Prop :=
  ∀ x : V 4, sp x ≠ 0 → x 0 ∈ Ioo 0 1 →
    ∃ w, FitsAt F w x ∧
      ∀ᶠ R in atTop, StripVac 100 (w R) x

/-- The gate data after dilation match the model. This is on germs
along the gate; we don't need to know anything uniformly about the
size of the open sets exhibiting equality. -/
def Gate (F : Form) (G : ℝ) (h : V 4 → Mat 4 4) : Prop :=
  ∀ x : V 4, sp x ≠ 0 → x 0 = G →
    ∃ w, FitsAt F w x ∧
      ∀ᶠ p : ℝ × V 4 in atTop ×ˢ 𝓝 x, p.2 0 = G →
        w p.1 =ᶠ[𝓝 p.2] Coord.pullback (Static.dil p.1) h

def Upgrade (G : ℝ) : Prop :=
  ∀ {F : Form} {href hgate h : V 4 → Mat 4 4} {j k : ℕ} {Ymax T₀ T ε C : ℝ},
    Regular F → Tests F → Gate F G h →
    100 ≤ j → 100 ≤ k → G < Ymax → T ≤ T₀ →
    Ref j href Ymax T₀ →
    0 ≤ ε → ε * wt false T ≤ 1/20 →
    FarOutput k false href hgate h G T ε C →
    StrongEst h T

end Model

class WinAPI : Prop where
  tiny : ∀ᶠ G in 𝓝[>] (0 : ℝ), Model.Upgrade G

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far
