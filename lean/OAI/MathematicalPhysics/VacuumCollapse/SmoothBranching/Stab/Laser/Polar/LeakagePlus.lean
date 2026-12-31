module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.SolveInnerAPI

/-!
# Quantitative leakage

Refine the control at bandwidth/cap ε to require only width reduced by a
constant factor on input. The cost can depend on the longitudinal frequency k.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar

set_option autoImplicit false

@[expose] public section

open Set
open scoped FastInstances FastInstances.Normed

class LeakagePlus : Prop where
  control (k : ℤ) {φ : V 3 → ℝ} (hφ : BlendPhase φ) :
    ∃ c : ℝ, c ∈ Ioc 0 1 ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ f l : V 3 → ℂ, Laurent f → (k ≠ 0 → RapidOff (c*ε) f) → Outgoing k l →
        ModeBand (c*ε) k (helm k (ph φ k f + l)) →
          ModeBand ε k (ph φ k f + l) ∧
          (k ≠ 0 → ∀ d, rad d = 1 → d 2 < 1 - ε → RightFlat (fun p ↦ l (p⁻¹ • d)))

theorem LeakagePlus.retention [LeakagePlus] (k : ℤ) {φ : V 3 → ℝ} (hφ : BlendPhase φ) :
    ∃ c : ℝ, c ∈ Ioc 0 1 ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ f : V 3 → ℂ, Laurent f → (k ≠ 0 → RapidOff (c*ε) f) →
        ModeBand (c*ε) k (helm k (ph φ k f)) → ModeBand ε k (ph φ k f) := by
  obtain ⟨c, hd, hc⟩ := LeakagePlus.control k hφ
  refine ⟨c, hd, fun ε he he' f hf hr hb ↦ ?_⟩
  have h0 : Outgoing k 0 := ⟨contDiff_const, 0, contDiff_const, fun r _ d _ ↦ by simp⟩
  specialize hc ε he he' f 0 hf hr h0
  rw [add_zero] at hc
  exact (hc hb).1

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar
