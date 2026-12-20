module
public import OAI.NumberTheory.BSD.RADCOM.C02.Overture

public section

namespace OAI.NumberTheory.BSD.RADCOM.C02

open Tape

class Opening : Prop where
  start :
    ∃ C : ℝ, 0 < C ∧
    ∃ D₀ : ℕ → ℕ,
    ∀ K : NF, FieldOK K → ∀ (M : WeightPlan) (A : Finset Nat.Primes)
      [Fintype (Local K A)], A.Nonempty → Overture C D₀ K M A

class Synchronization : Prop where
  finish {C : ℝ} {D₀ : ℕ → ℕ} {K : NF} {M : WeightPlan} {A : Finset Nat.Primes}
    [Fintype (Local K A)] :
    A.Nonempty → Overture C D₀ K M A → Festival C D₀ K M A

theorem festival [Opening] [Synchronization] : FestivalTheorem where
  exists_festival := by
    obtain ⟨C, p, D₀, h⟩ := Opening.start
    refine ⟨C, p, D₀, fun K hK M A hA => ?_⟩
    have := local_finite K A
    let := Fintype.ofFinite (Local K A)
    exact Synchronization.finish hA (h K hK M A hA)

end OAI.NumberTheory.BSD.RADCOM.C02
