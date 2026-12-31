module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveSpectralFloquetDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveSpectralQuasi -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Spectral.QuasiAux

-- internal

/-!
# No decaying observation

For a real-linear observation and a forward orbit in the closed outer
spectral subspace (modulus at least one), decay implies vanishing.
Uses finite-dimensionality and an induction dropping an eigenvalue
via a quadratic recurrence. See `QuasiAux`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.QuasiCompact

set_option autoImplicit false

noncomputable section

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {A : E →L[ℂ] E}

theorem no_decay_obs (h : QuasiCompact A 1)
    (T : E → ℝ) (hsub : ∀ x y, T (x - y) = T x - T y)
    (hsmul : ∀ (c : ℝ) x, T ((c : ℂ) • x) = c * T x)
    (x : E) (hx : outerProj A 1 x = x)
    (ht : Tendsto (fun n : ℕ => T ((A ^ n) x)) atTop (𝓝 0)) :
    T x = 0 := /-impl-/ by
  have := h.finite
  have hl : Spectral.RealLin (fun x => (T x : ℂ)) := by
    constructor
    · intro v w
      dsimp only
      rw [hsub, Complex.ofReal_sub]
    · intro c v
      dsimp only
      rw [hsmul, Complex.ofReal_mul, smul_eq_mul]
  apply Complex.ofReal_eq_zero.mp
  refine Spectral.outer_no_decay h.left _ hl x ⟨x, hx⟩ ?_
  simpa only [Complex.ofReal_zero, Function.comp_def] using
    (Complex.continuous_ofReal.tendsto _).comp ht

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.QuasiCompact
