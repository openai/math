module
public import OAI.NumberTheory.BSD.RADCOM.C02.Productive
public import OAI.NumberTheory.BSD.RADCOM.C02.Lift
public import OAI.NumberTheory.BSD.RADCOM.C02.Tape.Transmitter

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Tape

open OAI.NumberTheory.HeckeWeil AR Ent G C02 OAI.NumberTheory.RankCircuits

/-- Simultaneous approximation. -/
class Approximation [IntegralAPI] [RecognitionAPI.{1}] : Prop where
  exists_system :
    ∃ C : ℝ, 0 < C ∧
    ∃ D₀ : ℕ → ℕ,
    ∀ F : NF, FieldOK F → ∀ M : WeightPlan,
    ∃ (S : Sys M.scale (weight F)) (T : Stage (weight F)),
      S.FullEA ∧ T.Refined ∧
      Productive F (fun v x => ‖v.2 x‖) (fun _ => True) D₀ T ∧
      Nonempty (GaussianLift S T) ∧
      Nonempty (Transmitter F M C S)

end OAI.NumberTheory.BSD.RADCOM.Tape
