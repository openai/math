module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcColumns

-- internal

/-!
# Regularity bootstrap along a curve
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section

open Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ∞} {f : ℝ → E} {t : ℝ}

lemma CAt.succ_of_hasDerivAt {v : ℝ → E}
    (hd : ∀ᶠ u in 𝓝 t, HasDerivAt f (v u) u)
    (h : CAt n v t) : CAt (n+1) f t := /-impl-/
  CAt.succ_of_hasFDerivAt hd
    (h.clm (ContinuousLinearMap.smulRightL ℝ ℝ E (ContinuousLinearMap.id ℝ ℝ)))

lemma ode_cAt {b : ℝ → E → E} (hb : CAt n (Function.uncurry b) (t, f t))
    (hd : ∀ᶠ u in 𝓝 t, HasDerivAt f (b u (f u)) u) : CAt (n+1) f t := /-impl-/ by
  have step {m : ℕ∞} (hm : m ≤ n) (h : CAt m f t) : CAt (m+1) f t :=
    CAt.succ_of_hasDerivAt hd ((hb.lower hm).comp (f := fun u ↦ (u, f u)) t
      (contDiffAt_id.prodMk h))
  have finite (k : ℕ) (hk : k ≤ n) : CAt k f t := by
    induction k with
    | zero =>
      exact contDiffAt_zero.mpr
        ⟨_, hd, fun _ h ↦ h.continuousAt.continuousWithinAt⟩
    | succ k ih =>
      rw [Nat.cast_succ] at hk ⊢
      have h := le_self_add.trans hk
      exact step h (ih h)
  apply step le_rfl
  cases n with
  | top => exact contDiffAt_infty.mpr fun k ↦ finite k le_top
  | coe k => exact finite k le_rfl

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
