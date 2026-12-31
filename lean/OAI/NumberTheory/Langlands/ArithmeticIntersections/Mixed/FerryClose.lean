module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Ferry
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimNeutral

/-!
# Generic cut passage laws
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith Filter

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}

theorem ferry (p : Passage U R S) : Ferry p where
  ui hn hr := .of_neutral hr hn
  neutral := Bridge.neutral
  uniq := Bridge.Cut.unique
  rank := Bridge.Cut.tendsto_rk
  congr := Bridge.Cut.congr_dist
  top := Bridge.Cut_top
  bot := Bridge.Cut_bot
  inf := Bridge.Cut.inf
  sup := Bridge.Cut.sup
  lower b _ _ h := by
    obtain ⟨u,hu⟩ := b.exists_Cut_of_tight (tight_of_bdd _ _ h)
    exact ⟨u,hu,hu.le_d h⟩
  aid := Bridge.mor_aid
  seq := Bridge.mor_seq
  sub b e f g := by
    simp_rw [sub_eq_add_neg, Bridge.mor_add, Bridge.mor_neg]
  push e f _ _ h := (Bridge.GenMor_mor _ e f).push h
  pull b _ f _ _ h := (b.GenMor_mor _ f).pull h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
