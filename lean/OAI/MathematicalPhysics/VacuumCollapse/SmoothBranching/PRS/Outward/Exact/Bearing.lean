module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardExactShaped
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact.CoreGLin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.BudgetScale

/-!
# Leading operator estimates

`Bearing` is the leading operator hypothesis in the high-norm peel:
up to order zero, the chamber operator admits an inverse gaining one
derivative. This is the role of the leading inverse in PRS III.I.
Estimates allow polynomial losses at the large scale K.

`Seal` is the plain estimate costing two derivatives, and `SealNear`
a comparison on smooth fields.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact

set_option autoImplicit false

public section

open Ultra

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]

structure Bearing (K P : Hy ℝ) (z : Hy ℂ) (r : ℝ) (op : Hy (Ground E → Ground E)) : Prop where
  win (s : ℕ) : 100000000 ≤ s →
    Ev (GLin (shaped P z r s) op) ∧
    ∃ (t : Hy (Ground E → Ground E)) (C : Hy ℝ), C ≲[Budget.poly 0 K] 1 ∧
      Ev (GLin (shaped P z r s) t) ∧
      Ev (Storm.Win P z r s t C) ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ s → ∀ (u : Hy (Ground E)) (a : Hy ℝ),
        Ev ((shaped P z r s).mem u) →
        u ≲g[Budget.poly 0 K, shaped P z r j] a →
        op u - t u ≲g[Budget.poly 0 K, shaped P z r j] a

structure Seal (K P : Hy ℝ) (z : Hy ℂ) (r : ℝ) (op : Hy (Ground E → Ground E)) : Prop where
  runs (s : ℕ) : 100000000 ≤ s →
    Runs (.poly 0 K) (shaped P z r s) (shaped P z r (s - 2)) op

structure SealNear (K P : Hy ℝ) (z : Hy ℂ) (r : ℝ)
    (op op' : Hy (Ground E → Ground E)) : Prop where
  near {u : Hy (Ground E)} :
    (∀ s : ℕ, u ≲g[Budget.poly 0 K, shaped P z r s] 1) →
    ∀ s : ℕ, op u - op' u ≺₀g[Budget.poly 0 K, shaped P z r s] 1

theorem Bearing.transfer [IsScalarTower ℝ ℂ E] {K P : Hy ℝ} {z : Hy ℂ} {r : ℝ}
    {op op' : Hy (Ground E → Ground E)} (h : Bearing K P z r op)
    (hl : ∀ s : ℕ, 100000000 ≤ s → Ev (GLin (shaped P z r s) op'))
    (hg : ∀ s : ℕ, 100000000 ≤ s → ∀ j : ℕ, 1 ≤ j → j ≤ s →
      ∀ (u : Hy (Ground E)) (a : Hy ℝ),
      Ev ((shaped P z r s).mem u) →
      u ≲g[Budget.poly 0 K, shaped P z r j] a →
      op' u - op u ≲g[Budget.poly 0 K, shaped P z r j] a) :
    Bearing K P z r op' := by
  constructor
  intro s hs
  obtain ⟨_, t, C, hb, ht, hw, he⟩ := h.win s hs
  refine ⟨hl s hs, t, C, hb, ht, hw, fun j hj hj' u a hu ha => ?_⟩
  simpa using shaped_evValid.add (hg s hs j hj hj' u a hu ha) (he j hj hj' u a hu ha)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact
