module

public import OAI.NumberTheory.Langlands.Mor.SatMono
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionPart

/-!
# A saturation criterion via factorization
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Offset

open scoped Ac
open Arith

variable {R : Arith}

theorem satMono_criterion {X Y : R.C} [IsBundle Y] {f : Mor X Y}
    (hf : (R.η.map f).Monic)
    (h : ∀ {Z} [IsBundle Z] (i : Mor X Z) (j : Mor Z Y),
      i ≫ₐ j = f → (R.η.map i).IsIso → j.Monic → i.IsIso) : f.SatMono := by
  let S := f.range.proj.pull (R.tors _)
  have hS : IsBundle S.quot := R.isBundle_quot_pull _ _ inferInstance
  have e : R.η.sub S = (R.η.map f).range := by
    unfold S
    rw [R.exact.sub_pull, R.sub_tors, Mor.pull_bot, ← R.exact.sub_ker,
      Sb.ker_proj, R.exact.sub_range]
  obtain ⟨i, hi⟩ := S.incl_monic.exists_lift f (by
    rw [Sb.range_incl, R.le_closed_iff _ _ hS, e, R.exact.sub_range])
  rw [← hi, AF.map_seq] at hf
  have ii : i.IsIso := h i S.incl hi (Mor.isIso_iff.mpr ⟨hf.of_seq, by
    rw [Mor.epic_iff_range, ← top_le_iff, ← (R.exact.map_monic S.incl_monic).push_le_push,
      ← Mor.range_seq, ← AF.map_seq, hi, Mor.push_top, ← e]
    exact le_rfl⟩) S.incl_monic
  rw [← hi]
  exact ⟨ii.monic.seq S.incl_monic, by
    rw [Mor.range_seq, ii.epic.range, Mor.push_top, Sb.range_incl]
    exact hS⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Offset
