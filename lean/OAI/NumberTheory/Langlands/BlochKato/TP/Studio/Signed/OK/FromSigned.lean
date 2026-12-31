module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.High
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Signed

/-!
# Grid meets via signed input
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Function Filter
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

namespace Signed

variable {P : Packets K} {E : Point} {S : Signed P E}

lemma OK.saw {c} (h : S.OK c) : P.Saw S.W where
  mono := h.mono
  meet {d e x m} hd he _ _ hm := by
    apply h.meet hd (he.sub (P.null_mark _ _)) (hd.sub (P.null_mark _ _))
    · intro y
      change _ ⊓ (_ - (mark x m : Paint K).1 y) ≤ _ - _
      by_cases hy : y = x
      · subst y
        simp
        rw [← sub_nonpos, inf_sub, sub_sub_sub_cancel_right, sub_sub_cancel, inf_comm, hm]
      · simp [hy]
    · intro r z
      simp
  test hne hd hq hqn _ _ hg :=
    (S.le_J.mp (h.subtract hd hne hq hqn).le).2 _ _ hg

end Signed

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
