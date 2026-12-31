module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic
import Mathlib.Analysis.Calculus.ImplicitContDiff

-- internal

/-!
# Local implicit solutions

Convenient formulations for solving in the last slot.
Test invertibility on the slice, and obtain an anonymous solution
with its regularity, equation and local uniqueness.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Filter Topology

theorem invertible_real {L : ℝ →L[ℝ] ℝ} (h : L 1 ≠ 0) : L.IsInvertible := /-impl-/ by
  refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (.mk0 _ h), ?_⟩
  ext
  exact one_mul _

variable {A E F : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {k : ℕ∞} {a : A}

theorem CAt.implicit_solution {x : E} {f : A × E → F}
    (hf : CAt k f (a, x)) (hk : 1 ≤ k)
    (hi : (fderiv ℝ (fun y => f (a, y)) x).IsInvertible) :
    ∃ g, CAt k g a ∧ g a = x ∧ (∀ᶠ b in 𝓝 a, f (b, g b) = f (a, x)) ∧
      ∀ᶠ p in 𝓝 (a, x), f p = f (a, x) ↔ g p.1 = p.2 := /-impl-/ by
  have hn : (k : WithTop ℕ∞) ≠ 0 := WithTop.coe_injective.ne (zero_lt_one.trans_le hk).ne'
  change (fderiv ℝ (f ∘ Prod.mk a) x).IsInvertible at hi
  rw [((hf.differentiableAt hn).hasFDerivAt.comp x (hasFDerivAt_prodMk_right a x)).fderiv] at hi
  exact ⟨_, hf.contDiffAt_implicitFunction hn hi, hf.implicitFunction_apply_self hn hi,
    hf.eventually_apply_implicitFunction hn hi,
    hf.eventually_apply_eq_iff_implicitFunction hn hi⟩

theorem CAt.implicit_solution_real {x d : ℝ} {f : A × ℝ → ℝ}
    (hf : CAt k f (a, x)) (hk : 1 ≤ k)
    (hd : HasDerivAt (fun y => f (a, y)) d x) (hne : d ≠ 0) :
    ∃ g, CAt k g a ∧ g a = x ∧ (∀ᶠ b in 𝓝 a, f (b, g b) = f (a, x)) ∧
      ∀ᶠ p in 𝓝 (a, x), f p = f (a, x) ↔ g p.1 = p.2 := /-impl-/ by
  refine hf.implicit_solution hk (invertible_real ?_)
  rw [hd.hasFDerivAt.fderiv]
  simpa using hne

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
