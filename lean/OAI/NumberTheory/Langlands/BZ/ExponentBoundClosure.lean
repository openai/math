module

public import OAI.NumberTheory.Langlands.BZ.ExponentBound
import OAI.NumberTheory.Langlands.BZ.SlopeTests
import OAI.NumberTheory.Langlands.BZ.StringClosure
import OAI.NumberTheory.Langlands.LocalFieldModulus

/-!
# Closure for ExponentBound
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

theorem exponentBound : AllExponentBound := by
  intro K _
  let := stringTheory K
  constructor
  intro _ _ _ a b h π i c hc
  have l := (lower_iff _ _).mpr hc
  let R (z : ℂ) := ‖z‖ ≤ (resCard K : ℝ) ^ (-c * a)
  obtain ⟨p,m,e,r⟩ := spectral_test h i (uniformizer K) 1 R (by
    intro x y xy rx _
    have u : 0 ≤ x.rank * (x.slope - c) := l _ xy
    rw [one_mul]
    change ‖_‖ ≤ _
    rw [norm_central_unif]
    subst a
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (one_lt_resCard K).le)
      (by linarith))
  rw [one_smul] at e
  exact ⟨p,m,e,r⟩

end OAI.NumberTheory.Langlands.BZ
