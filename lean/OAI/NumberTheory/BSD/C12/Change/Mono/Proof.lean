module
public import OAI.NumberTheory.BSD.C12.Change.Mono.MonoAPI
public import OAI.NumberTheory.BSD.C06.Lex.Length
public import OAI.NumberTheory.BSD.C15.Correction.Positive
public import OAI.NumberTheory.BSD.C06.Lex.Site
public import OAI.NumberTheory.BSD.AG.Pos.Diag
public import OAI.NumberTheory.BSD.C12.Gram.Spec
public import OAI.NumberTheory.BSD.AG.Marks.API
public import OAI.NumberTheory.BSD.C06.XP.Stage
public import OAI.NumberTheory.BSD.C06.XP.Existence
import OAI.NumberTheory.BSD.C12.Change.Mono.Strict
import OAI.NumberTheory.BSD.C12.Change.Mono.Finish
import OAI.NumberTheory.BSD.C06.XP.Good
import OAI.NumberTheory.BSD.C06.XP.Split
import OAI.NumberTheory.BSD.C03.Slope.Law
import OAI.NumberTheory.BSD.Cat.Neutral.Semistable

/-! # Undecorated strictness -/

namespace OAI.NumberTheory.BSD.C12.Change

open AG AC LexMod

public theorem monoAPI [stage.GradeAPI] [stage.PDDAPI] [stage.SetupAPI]
    [LexSiteAPI] [LexPSD] [LexLength] [MarkAPI]
    [XPAPI] [XPStageAPI] [BLex.ScoreAPI] :
    MonoAPI where
  diag := by
    intro E A _ _ P F G T k b hf hs hg d a c h
    obtain ⟨h1,h2⟩ := hg a c h
    have hx := P.valid_x d
    refine ⟨b.over.good P.parts (hf.exact.good hx) h1, ?_⟩
    have ht := (hf.slope_eval hx (hs _ hx)).tens_add h2
    rw [add_zero, ← Rat.cast_smul_eq_qsmul ℝ, map_smul, smul_eq_mul] at ht
    rw [Rat.cast_smul_eq_qsmul] at ht
    exact ht.viaIso (b.over.split P.parts _ _ hx h1.1).symm
  pencil E P := by
    simpa only [Triple.delta, one_smul] using
      MarkAPI.exists_row_pencil E P.row_valid.1 zero_lt_one
  strict h _ _ hf hg hn U := h.strict hf hg hn U
  finish h _ _ hf hg hn _ _ hq := h.finish hf hg hn hq

end OAI.NumberTheory.BSD.C12.Change
