module

public import OAI.NumberTheory.Langlands.SpCylAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mix.SpWin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mix.SpMixed
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowShadow

/-! Tangent and mixed cylinders: closure over evaluation results. -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

private theorem sheets {R : Arith} {v : R.Place} (s : Specialization v) [s.Good] :
    Mix.Sheets s := by
  intro C D
  exact ⟨{
    lift := fun Y => C.shadow (s.strip (-D) 0 C Y).form
    mono := fun Y Z h =>
      (C.shadow_le_shadow (s.strip_nonpos D C Y) (s.strip_nonpos D C Z)).mpr
        (s.monotone_strip _ _ _ h)
    rep := fun h => s.reduce_shadow_strip h C
    tensor := fun h => s.reduce_shadow_left h C
  }⟩

public theorem SpCylAPI.of_eval (hs : ∀ R : Arith, SlopeTensor R) [EvalRank] :
    SpCylAPI where
  winGapLaws {R _} e s _ C := letI := hs R; Mix.win_laws (sheets s) e C
  family {R _} s _ := letI := hs R; (sheets s).family

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
