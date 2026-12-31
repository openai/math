module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Wing

/-! # Continuation on a spatial wing -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial

set_option autoImplicit false

@[expose] public section
noncomputable section

open AP Set
open SmoothBranching.Ultra
open scoped Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-- Bootstrap-free a priori criterion for existence of a smooth extension
on the whole wing. Outflow walls of finite domains only need simple x-speed
bounds, away from x=0 for continuation. -/
structure Criterion (k : ℕ) (w : Wing) (A : ℝ) (seed : Seed) : Prop where
  large : 1 ≤ A
  ok : seed.Ok w A
  safe {b s} : Partial w A seed b s → Safe (b.Within w) s
  bounds {b : Hy Box} {s : Hy Raw} : Ev (Partial w A seed b s) →
    ∀ {p : Hy Pt}, Ev (b.Within w p) →
    ∀ {p₀ : Pt}, Near (𝓝 p₀) p → p₀.q ≠ 0 → 0 < p₀.x →
    JetAt .base k 1 (fun z : Pt => s z.ap) p

class ContinuationTheory : Prop where
  existence : ∃ k, ∀ {w A seed}, Criterion k w A seed → ∃ s, Extends w A seed s
  thin : ∀ {A : ℝ} {s s' : Raw}, 1 ≤ A →
    Works (Wing.past.domain A) s → Works (Wing.past.domain A) s' →
    IsEquiv s → IsEquiv s' →
    Safe (Wing.past.domain A) s → Safe (Wing.past.domain A) s' →
    (∀ p, Wing.past.domain A p → p.x = 0 → s p.ap = s' p.ap) →
    ∀ ε, (∀ p, Wing.past.band A p → p.x ≤ ε * Real.exp (p.t / 8) → s p.ap = s' p.ap) →
      ∀ p, Wing.past.domain A p → p.x ≤ ε * Real.exp (p.t / 8) → s p.ap = s' p.ap

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial
