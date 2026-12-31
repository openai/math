module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.StageTheory
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Swatch
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Tape.TapeValid

/-! # Scheduling swatches using selection -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Swatch
open Arith Meters

variable {B : Base} {K : LabelKit} {o : Loom K} {T : Script K}
    [HaveSun] [B.Valid] {P : Swatch B o T} {E : Set Nat.Primes}

theorem Valid.realize [Theory] (w : P.Valid E) (h : E.Nonempty) :
    ∃ D : Draft P.stage, D.Valid ∧ ∃ M : Sky.Screen B D.sky T,
      M.Valid E o.rate 1 ∧ (D.record M).Agrees P.tape E := by
  obtain ⟨D, hd⟩ := Theory.select P.stage w.stage
  exact ⟨D, hd, hd.coverage _ h w.tape⟩

theorem Valid.level [Theory] (w : P.Valid E) (h : E.Nonempty) : P.Level := by
  obtain ⟨_, hd, _, hm, e⟩ := w.realize h
  exact (hd.play _ hm).2.congr e

theorem Valid.issue [Theory] (w : P.Valid Set.univ) :
    ∃ D : Draft P.stage, D.Valid ∧ ∃ M : Sky.Screen B D.sky T,
      M.Valid Set.univ o.rate 1 ∧ ∀ d, M.mark D.lift d = P.mark d := by
  obtain ⟨D, hd, M, hm, e⟩ := w.realize Set.univ_nonempty
  refine ⟨D, hd, M, hm, ?_⟩
  intro d
  unfold mark
  rw [← e.eq]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Swatch
