module
public import OAI.NumberTheory.BSD.RADCOM.C02.Tape.Raw
public import OAI.NumberTheory.BSD.RADCOM.C02.Productive

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C02

open OAI.NumberTheory.HeckeWeil AR G

open OAI.NumberTheory.RankCircuits Tape

abbrev localNorm (K : NF) (A : Finset Nat.Primes) (v : Local K A) (x : K) : ℝ :=
  ‖v.val.2 x‖

/-- The metric stage target. -/
def Festival (C : ℝ) (D₀ : ℕ → ℕ) (K : NF) (M : WeightPlan)
    (A : Finset Nat.Primes) : Prop :=
  ∃ T : Stage (localWeight K A),
    Productive K (localNorm K A) (fun _ => True) D₀ T ∧
    ∃ a : Anchored M.scale T, Raw K M C A id a

class FestivalTheorem : Prop where
  exists_festival :
    ∃ C : ℝ, 0 < C ∧
    ∃ D₀ : ℕ → ℕ,
    ∀ K : NF, FieldOK K → ∀ M : WeightPlan, ∀ A : Finset Nat.Primes,
      A.Nonempty → Festival C D₀ K M A

end OAI.NumberTheory.BSD.RADCOM.C02
