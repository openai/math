module

public import OAI.NumberTheory.Langlands.Bose.Columns.Statement
import OAI.NumberTheory.Langlands.Bose.Columns.Book.Lists
import OAI.NumberTheory.Langlands.Bose.Columns.Book.Alphabet
import OAI.NumberTheory.Langlands.Tensor.SheetClosure
import OAI.NumberTheory.Langlands.Bose.Columns.Defining

/-! # Bose column formula -/

namespace OAI.NumberTheory.Langlands.Bose.Columns
open Tensor

/-- Paper VII Wv:bose:formula and Wv:bose:lift -/
public theorem formula : Formula := by
  constructor
  · intro E _ _ _ _ _ _ q
    exact ⟨_, (defining q _).mpr rfl, fun _ => (defining q _).mp⟩
  intro E K I J _ _ _ _ _ _ _ _ _ _ o a L p τ q hp na hg hq gap units μ identities
  have cut : CutOK K q := by
    rcases hq with h|h
    · rw [h]; exact CutOK.zero K
    exact CutOK.of_char h
  have := sheetAPI
  let σ : Stage E K :=
    ⟨p, τ, 1, zero_lt_one, hp, hp.sheet, Price.flatGap_dist hg, na⟩
  have euc : σ.Euclidean := funext fun x => (hg 0 x).trans (dist_zero_left x)
  let B : Book E K I J := ⟨σ, ⟨q,o⟩, a, L, euc, cut, gap, units⟩
  rw [(defining q _).mp identities]
  exact ⟨B.result.1, (B.alphabet rfl).trans B.result.2⟩

end OAI.NumberTheory.Langlands.Bose.Columns
