module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScalarSeed.API
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Sep
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScalarSeed.Results
import OAI.NumberTheory.Langlands.Separation.NormalProof

/-!
# Seed closure
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Finish

open Separation

theorem seed : ScalarSeed.UniformSeed (fun C => Separating C) := by
  exact ScalarSeed.results.seed normalAPI.1

open Real Filter

/-- Uniform arithmetic statement. Rational matrices include the integral case. -/
theorem arithmeticSeed :
    ∃ b > 0, ∀ᶠ D : ℕ in atTop,
      let d := b * √(log D)
      ∀ (R : Arith) [LengthComplete R.N], Separating R.N →
        ∀ (I : Type) [Finite I], Nat.card I = D →
          ∀ (Γ : Type) [Fintype Γ] (a : Γ → ℝ), (∀ g, 1 ≤ a g) →
            ∑ g, exp (-a g) < 1 / 2 →
            ∀ w : Γ → Matrix I I ℚ,
              ∃ (P : R.N) (F : NFlag ⌊d⌋₊ (Sb (copies I P))),
                0 < len R.N P ∧ d/200 ≤ F.switchRms ∧
                ∀ g (s : ℝ), (bipro.scalar P (w g)).Sends
                  (F.ge ⌈s⌉₊) (F.ge ⌈s-a g⌉₊) := by
  obtain ⟨b,hb,t⟩ := seed.{0}.manuscript
  refine ⟨b,hb,t.mono ?_⟩
  intro D h d R _
  exact h R.N

end Finish

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
