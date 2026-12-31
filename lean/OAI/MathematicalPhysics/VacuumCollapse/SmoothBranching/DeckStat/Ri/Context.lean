module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Trace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.System
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Core

/-!
# Setting for the trace arguments

Background at a fixed family parameter; effective metric and suture.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Micro Render Stat Stat.D
open scoped FastInstances FastInstances.Elementwise Matrix
sb_fix_matrix

/-- Background physical brightness at an anchor. -/
def glow (d : Core) : Glow :=
  Gas.phys (Gas.light d.g (d.launch ^ 2))

structure Context (d : Hy Core) : Prop extends Background d where
  exact : Ev (ExactData d)
  sound : Ev (∃ k, Gas.Sound k d.g)
  halo {x : Hy (V 4)} : Ev (x ≠ 0) → Halo 1 {a | Sliced (EAlg.mat a)} (d.g x)

structure Staging (d : Hy Core) (P : Hy Plan) (ℓ : Hy ℝ) (bkg : Side → Fields) :
    Prop extends Room P ℓ where
  clean (n : ℕ) : Ev (P.Clean n ℓ (Cyl.met d.g))
  good (i : Side) : (bkg i).Good P ℓ (Cyl.met d.g) (glow d) i
  backdrop (i : Side) : Ev ((bkg i).base0 = backdrop P ℓ i (Cyl.met d.g))

/-- Trace below a high spatial frequency cap. -/
def limited (P : Plan) (ℓ : ℝ) (i : Side) (N : ℝ) : Tensor →ₗ[ℝ] Report :=
  ((lpLow (N ^ 2 / 8)).restrictScalars ℝ).comp (traceRaw P ℓ i)

theorem limited_apply (P : Plan) (ℓ : ℝ) (i : Side) (N : ℝ) (h : Tensor) :
    limited P ℓ i N h = lpLow (N ^ 2 / 8) (traceRaw P ℓ i h) := rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri
