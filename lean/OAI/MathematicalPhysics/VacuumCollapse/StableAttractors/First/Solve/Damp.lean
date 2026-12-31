module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Gentle

/-!
# Ray estimate for the high-frequency solver

Let `λ` be normalized frequency and `r` be Euclidean length (`len`).
`Damps n` bounds the outgoing growth of `λ` in terms of that of `r`.
Thus in a good setting (complete rays, `r` grows at least exponentially,
allowing a constant factor), the solver's commutator weights `λ^d / r²` decay
for `0 ≤ d ≤ 2n+1`. See `CoatAPI` for the application.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve

set_option autoImplicit false

@[expose] public section
noncomputable section

open Red

/-- Upper bound on normalized frequency on outgoing steps. -/
def Damps (n : ℕ) (g : Met) : Prop :=
  ∃ ν ∈ Set.Ico (0 : ℝ) (1 / (n + 1 : ℝ)), ∃ K : ℝ,
    ∀ z ∈ rays, ∀ s : ℝ, 0 ≤ s * z.1 0 →
      rayFreq (rayFlow g s z) ≤ K * (len (rayFlow g s z).1 / len z.1) ^ ν * rayFreq z

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve
