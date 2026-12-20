module

public import OAI.NumberTheory.BSD.C08.Mixed.API
public import OAI.NumberTheory.BSD.C12.Recipe.API
public import OAI.NumberTheory.BSD.C12.Gram.Spec
public import OAI.NumberTheory.BSD.C06.XP.Existence
public import OAI.NumberTheory.BSD.C06.XP.Stage
public import OAI.NumberTheory.BSD.C06.Lex.Cogen
public import OAI.NumberTheory.BSD.AG.Grade.API
import OAI.NumberTheory.BSD.C08.Mixed.Weave
import OAI.NumberTheory.BSD.C12.BLex.XPExistence
import OAI.NumberTheory.BSD.AG.Widths.Add
import OAI.NumberTheory.BSD.C12.Gram.Split

namespace OAI.NumberTheory.BSD.C08.Mixed

open RankCircuits.EC (Geo)

variable [LexMod.XPAPI] [LexMod.XPStageAPI] [LexCogenAPI]
variable [BLex.ScoreAPI] [AG.stage.GradeAPI]

private theorem prices {A : AC} [A.Tensor]
    {E : Geo} {x y : Axis} (hn : x ≠ y) (hc : x.color = y.color)
    (hx : x.div = true) (hy : y.div = true)
    {k : A.KLin Kalg} {F : BLex (widthChart E {x}) A}
    {H : BLex (widthChart E {y}) A}
    (ex : F.Exact) (lin : F.IsLinear k) (pos : 0 < F.base.rank)
    (h : H.IsLine k) :
    Prices F H := by
  have p : FParts₂ {x} {y} ({x} ∪ {y}) := ⟨by simp [hn], by simp⟩
  let a := (p.canBBox k lin h.linear).isBox
  have ok := a.box_exact p ex h.exact
  refine ⟨fun _ => ?_, fun b => ?_, (ex.rank_eval 0).symm, ?_⟩
  · rw [kernelLine, ok.rank_eval, a.base.rank_eq, AC.Bundle.rank_tens,
      h.rank, mul_one]
  · have gx : GoodRowIn ({x} ∪ {y}) y.color x.row := .axis (by simp) hc hx
    have gy : GoodRowIn ({x} ∪ {y}) y.color y.row := .axis (by simp) rfl hy
    have g : GoodRowIn ({x} ∪ {y}) y.color (row x y b) := by
      cases b
      · exact gx.sub gy
      · exact gx.add gy
    rw [kernelLine, ok.mass_eval (g.outer.nsmul 2).neg,
      a.base.mass_eq, AC.Bundle.mass_tens, a.base.rank_eq,
      AC.Bundle.rank_tens, h.mass, h.rank, map_neg, two_smul,
      map_add, ← BLex.pair_self,
      ← (a.agree_left p ex h.exact h.rank_pos).row
        (Finset.mem_singleton_self _) (Finset.mem_singleton_self _),
      ← (a.agree_right p ex h.exact pos).row
        (Finset.mem_singleton_self _) (Finset.mem_singleton_self _)]
    cases b <;>
      simp only [row, coeff, Lens.price, polar, map_sub, map_add,
        LinearMap.add_apply, LinearMap.sub_apply,
        BLex.pair_comm _ y.row x.row] <;>
      ring
  · rw [ex.mass_eval .zero, map_zero, mul_zero, add_zero]

public theorem api [CoreAPI] [InduceAPI] [C12.RecipeAPI] : MixedAPI where
  mixed t := t.mixed
    (fun z => prices t.ne t.color t.x_div t.y_div (t.line z).exact
      (t.line z).linear (t.line z).rank_pos t.horizontal)
    (prices t.ne t.color t.x_div t.y_div t.exact t.linear
      (by rw [← t.exact.rank_eval 0, t.rank]; exact t.pos)
      t.horizontal)

end OAI.NumberTheory.BSD.C08.Mixed
