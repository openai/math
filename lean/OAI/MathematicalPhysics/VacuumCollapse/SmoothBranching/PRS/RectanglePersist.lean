module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Wave.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.ReduceLambda

/-!
# Persistence over finite slabs

High-regularity stage solutions near a reference of lower regularity are produced
in two steps. First track the reference by a low-regularity solver, then upgrade,
as in the rectangle restoration in PRS VI. This is the periodic-slab ingredient for
the second step; no uniformity in high norms is needed.

Compare `WaveAPI.smooth` for a smooth upgrade and `SymSystem.reg` for the
first-order version.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false

public section

open Set PDE
open scoped ContDiff Matrix.Norms.Elementwise

/-- High regularity of parameters, data and residual upgrades a solution on the same slab. -/
class Persist : Prop where
  wave {P E : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (W : Wave P E)
    {a b τ : ℝ} (hτ : τ ∈ Ioo a b)
    {p : V 4 → P} {u : V 4 → E} {n : ℕ∞ω} (hn : n ≤ ∞)
    (pp : PerOn (Ioo a b) p) (pu : PerOn (Ioo a b) u)
    (hu : ContDiffOn ℝ 12 u (slab (Ioo a b)))
    (hpu : ∀ x ∈ slab (Ioo a b), (p x, u x) ∈ W.dom)
    (hp : ContDiffOn ℝ (n + 12) p (slab (Ioo a b)))
    (hd : ContDiff ℝ (n + 12) (slice u τ))
    (he : ContDiff ℝ (n + 12) (slice (pd 0 u) τ))
    (hr : ContDiffOn ℝ (n + 12) (W.resid p u) (slab (Ioo a b))) :
    ContDiffOn ℝ n u (slab (Ioo a b))
  ein (Λ : ℝ) {a b τ : ℝ} (hτ : τ ∈ Ioo a b)
    {S : V 4 → Ein.Settings} {g : V 4 → Mat 4 4} {n : ℕ∞ω} (hn : n ≤ ∞)
    (pS : PerOn (Ioo a b) S) (pg : PerOn (Ioo a b) g)
    (hg : ContDiffOn ℝ 12 g (slab (Ioo a b)))
    (hs : ∀ x ∈ slab (Ioo a b), Sliced (g x))
    (hS : ContDiffOn ℝ (n + 12 + 1) S (slab (Ioo a b)))
    (hd : ContDiff ℝ (n + 12) (slice g τ))
    (he : ContDiff ℝ (n + 12) (slice (pd 0 g) τ))
    (hr : ContDiffOn ℝ (n + 12) (Ein.FΛ Λ S g) (slab (Ioo a b))) :
    ContDiffOn ℝ n g (slab (Ioo a b))

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
