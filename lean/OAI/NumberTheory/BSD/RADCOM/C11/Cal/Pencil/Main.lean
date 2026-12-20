module

public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Pencil.Select
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Service.Basic
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Service.Pencil
import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Pencil.Cover
import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Frame.Tests
import OAI.NumberTheory.BSD.RADCOM.C11.World.RawTest
import OAI.NumberTheory.BSD.RADCOM.C11.World.TestLaw
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Side

/-!
# Pencil selection for Stage A

The trace is a positive test of the realified primary degree.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C11.CAL.Pencil

variable {C : Sheet} [C.Tensor] [C.Linear KB] [C.Length] [C.Complete] [C.Rectangle]
  {A : StageA C} {β : Beta} {K γ ε : ℝ}

private lemma reels (h : A.Valid β K γ ε) :
    Reels A ((A.raw.realLetter β).test (A.hTrace β)) where
  sound := by
    have law : (A.raw.realLetter β).MatrixLaw := h.raw.realLetter_law
    refine ⟨law.test (A.hTrace_nonneg β), fun f => ?_, fun a => ?_⟩
    · refine law.integral (A.hTrace_nonneg β) fun p => ?_
      rw [Quat.realLetter_probe]
      exact (h.integral.letter _).B f
    · refine law.integral (A.hTrace_nonneg β) fun p => ?_
      rw [Quat.realLetter_probe]
      exact (h.integral.letter _).σ a
  reg _ := Iff.rfl
  trace Y hy :=
    (((A.primary_fin β Y).mpr hy).adm_of_bot h.good.deg_bot).fd_test (A.hTrace β)
      |>.trans (h.tr_eq hy)

public theorem select [SectionBasic] [SectionPencil] : Selection :=
  selection fun h => ⟨cover h, _, reels h⟩

end OAI.NumberTheory.BSD.RADCOM.C11.CAL.Pencil
