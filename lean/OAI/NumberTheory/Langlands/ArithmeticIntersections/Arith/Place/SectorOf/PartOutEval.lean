module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PartOut
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PicksNested
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window

/-!
# Lengths after projection to a sector
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SectorOf

variable {R : Arith} {u v : R.Place} [Grouping R] [GroupingEval R]
    {a b : ℝ} {X : R.C}

lemma len_expand_partOut (h : v.SectorOf u) (d : v.Eval) (S : Sb (u.reduce a b X)) :
    d.len ((u.partOut v a b X).push S).obj = (d.expand u).len S.obj := by
  have hS := (u.isLocal_reduce ..).of_monic S.incl_monic
  rw [h.eval.len_expand d hS]
  obtain ⟨f⟩ := h.iso_partOut S
  have mono {X Y : R.C} {g : Mor X Y} (hy : v.IsLocal Y) (hg : g.Monic) : d.len X ≤ d.len Y := by
    rw [d.len_exact hy ⟨hg, g.exact_range, Sb.proj_epic _⟩]
    exact le_add_of_nonneg_right (d.len_nonneg _)
  exact le_antisymm (mono (h.partIsLocal hS) f.hom_monic)
    (mono ((h.partIsLocal hS).of_iso f) f.symm.hom_monic)

lemma len_partOut (h : v.SectorOf u) {e : u.Eval} (p : e.Picks v) (S : Sb (u.reduce a b X)) :
    (e.part v).len ((u.partOut v a b X).push S).obj = e.len S.obj := by
  rw [h.len_expand_partOut, h.part_expand p]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SectorOf
