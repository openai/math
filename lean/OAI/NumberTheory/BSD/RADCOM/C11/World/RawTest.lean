module
public import OAI.NumberTheory.BSD.RADCOM.C11.World.RawGroup
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Test
import OAI.NumberTheory.BSD.RADCOM.HMat.Analysis

/-!
# Probes on realified quaternionic charts

Relates `w.real`, `w.realLetter` evaluated at probes to the underlying
word family. The law results for all probes are convenient for
the PSD-test API.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11
open Energy

variable {C : Sheet} [C.Tensor] {W : C.Ob} {σ : Type} [Fintype σ] [DecidableEq σ]
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

namespace Quat
variable (w : Quat W σ) (β : Beta)

theorem real_probe (p : Probe (β.dims ((I × σ) × Fin 4))) :
    (w.real β I).probe p = w.words.chart (separate ((QMat.split _).vec p.vec)) :=
  congrArg (w.chart I).map (funext fun g => β.realify_quad g p.vec)

theorem realLetter_probe (p : Probe (β.dims (σ × Fin 4))) :
    (w.realLetter β).probe p = w.words.letter ((QMat.split _).vec p.vec) := by
  rw [words_letter]
  exact congrArg w.letter.map (funext fun g => β.realify_quad g p.vec)

theorem real_test_sq (x : (I × σ) × Fin 4 → ℝ) :
    (w.real β I).test (β.sq x) = w.words.chart (separate ((QMat.split _).vec x)) := by
  rw [← β.probe_sq, Chart.test_sq, real_probe]; rfl

theorem realLetter_test_sq (x : σ × Fin 4 → ℝ) :
    (w.realLetter β).test (β.sq x) = w.words.letter ((QMat.split _).vec x) := by
  rw [← β.probe_sq, Chart.test_sq, realLetter_probe]; rfl

theorem real_test_coord (x : QCol (I × σ)) :
    (w.real β I).test (β.sq (QMat.coord x)) = w.words.chart (separate x) := by
  rw [real_test_sq, QMat.split_vec_coord]

theorem realLetter_test_coord (x : QCol σ) :
    (w.realLetter β).test (β.sq (QMat.coord x)) = w.words.letter x := by
  rw [realLetter_test_sq, QMat.split_vec_coord]

variable [C.Length] [C.Rectangle] [C.Linear KB]
variable {w} {β}

theorem Law.real_law (h : w.Law) (p : Probe (β.dims ((I × σ) × Fin 4))) :
    ((w.real β I).probe p).Law := by
  rw [real_probe]
  exact h.law.law _

theorem Law.realLetter_law (h : w.Law) (p : Probe (β.dims (σ × Fin 4))) :
    ((w.realLetter β).probe p).Law := by
  rw [realLetter_probe]
  exact h.law.law_letter _

theorem Law.real_columns (h : w.Law) (p : Probe (β.dims ((I × σ) × Fin 4))) :
    ((w.real β I).probe p).Columns := by
  rw [real_probe]
  exact h.law.columns _

theorem Law.realLetter_columns (h : w.Law) (p : Probe (β.dims (σ × Fin 4))) :
    ((w.realLetter β).probe p).Columns := by
  rw [realLetter_probe]
  exact h.law.columns_letter _

theorem Law.real_scalars (h : w.Law) (p : Probe (β.dims ((I × σ) × Fin 4))) :
    ((w.real β I).probe p).Scalars KB := by
  rw [real_probe]
  exact h.scalars _

theorem Law.realLetter_scalars (h : w.Law) (p : Probe (β.dims (σ × Fin 4))) :
    ((w.realLetter β).probe p).Scalars KB := by
  rw [realLetter_probe]
  exact Words.Scalars.letter h.scalars _

end Quat

namespace Raw.Valid
variable [C.Length] [C.Rectangle] [C.Linear KB] [C.Complete] {w : Raw W σ} {β : Beta}

theorem chart_d (h : w.Valid β) (A : (W.word I).Col) :
    (w.chart I).d A = 0 :=
  HMat.eq_zero_of_quad (fun x => h.total (separate x) A)


theorem letter_d (h : w.Valid β) (A : W.Col) :
    w.letter.d A = 0 := by
  apply HMat.eq_zero_of_quad
  intro x
  have := Words.ZeroTotal.letter h.total x A
  rw [Quat.words_letter] at this
  exact this

theorem real_d (h : w.Valid β) (A : (W.word I).Col) :
    (w.real β I).d A = 0 := by
  change β.realify ((w.chart I).d A) = 0
  rw [h.chart_d, map_zero]

theorem realLetter_d (h : w.Valid β) (A : W.Col) :
    (w.realLetter β).d A = 0 := by
  change β.realify (w.letter.d A) = 0
  rw [h.letter_d, map_zero]

end Raw.Valid
end OAI.NumberTheory.BSD.RADCOM.C11
