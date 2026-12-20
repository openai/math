module

public import OAI.NumberTheory.BSD.C12.Gram.Spec
public import OAI.NumberTheory.BSD.C12.BLex.Rename
import OAI.NumberTheory.BSD.C12.BLex.WidthRaw
import OAI.NumberTheory.BSD.Cat.Neutral.Semistable
import OAI.NumberTheory.BSD.AG.Widths.ProjectPull
import OAI.NumberTheory.BSD.AG.Widths.Row

/-!
# Change of variables for real scores

* For an affine change, the base is isomorphic to evaluation at the offset.
  Lines stay lines under linear changes.
* For exact families the score is natural (on the space of real widths).
  Also on all widths, if the linear part is block-compatible in both directions.
-/

-- Speed up `Kalg` instance search.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

public section
noncomputable section
namespace OAI.NumberTheory.BSD.BLex

open RankCircuits.EC (Geo)
open AC

variable [AG.stage.GradeAPI]
variable {E : Geo} {s t : Scope} {A : AC} {F : BLex (widthChart E s) A}
variable {B T W : Width} {f : Axis → Axis}

section
variable (F)

/-- Base after change, via width zero. -/
def baseAfterChange (c : WidthAffine t s) :
    (F.change c).base ≅ᵦ F.eval c.T :=
  (F.change c).evalZero.symm.trans
    (F.evalCongr (congrArg _ c.wt_zero))

def baseAfterLinear (c : WidthAffine t s) (hz : c.T = 0) :
    (F.change c).base ≅ᵦ F.base :=
  ((F.baseAfterChange c).trans (F.evalCongr (congrArg _ hz))).trans F.evalZero

end

namespace IsLine

variable [A.Tensor] {k : A.KLin Kalg} (h : F.IsLine k)
include h

theorem change (c : WidthAffine t s) (hz : c.T = 0) :
    (F.change c).IsLine k where
  linear := h.linear.change c
  exact := h.exact.change c
  rank := (F.baseAfterLinear c hz).rank_eq.trans h.rank
  neutral := (F.baseAfterLinear c hz).neutral_iff.mpr h.neutral

theorem subst (hb : RoundSubst B) (hs : B.On t s) : (F.subst hb hs).IsLine k :=
  h.change (.linear hb hs) rfl

theorem shrink (ht : t ⊆ s) : (F.shrink ht).IsLine k :=
  h.change (.incl ht) rfl

theorem rename (ρ : RenameEq s t f) : (F.rename ρ).IsLine k :=
  h.change ρ.affine rfl

end IsLine

namespace Exact

variable [ScoreAPI] (h : F.Exact)
include h

section general
variable (c : WidthAffine t s)

theorem rank_change : (F.change c).base.rank = F.base.rank :=
  (F.baseAfterChange c).rank_eq.trans (h.rank_eval _)

theorem mass_change :
    (F.change c).base.mass = F.base.mass + F.base.rank * F.score c.T :=
  (F.baseAfterChange c).mass_eq.trans (h.mass_eval c.valid)

theorem score_change_good (hw : GoodWidthIn t W) :
    (F.change c).score W = F.score (pullW c.A W) := by
  refine (h.change c).score_compare h hw (c.pull_valid hw) (h.rank_change c) ?_
  rw [change_eval, h.mass_eval (c.wt_valid hw), h.mass_eval (c.pull_valid hw),
    h.mass_change c, c.wt_eq hw, _root_.map_add, mul_add]
  abel

theorem score_change_real (hw : RealWidth W) :
    (F.change c).score W = F.score (pullW c.A W) := by
  have m : (F.change c).score (W.restrict t t) = F.score (pullW c.A (W.restrict t t)) :=
    linear_ext_real (g := F.score.comp (pullWLinear c.A))
      (fun _ => h.score_change_good c) ⟨hw.restrict t, .restrict⟩
  rwa [score_restrict, ← pullW_proj, pullW_pullW, c.shape.1.proj_mul] at m

theorem score_change_project (W : Width) :
    (F.change c).score W = F.score (pullW c.A (projectWidth W)) := by
  rw [← score_project, h.score_change_real c (realWidth_projectWidth W)]

theorem score_change (ha : RealSubst (star c.A)) (W : Width) :
    (F.change c).score W = F.score (pullW c.A W) := by
  rw [h.score_change_project, ← projectWidth_pullW c.subst.toRealSubst ha,
    score_project]

theorem pair_change (ha : RealSubst (star c.A)) (x y : MarkRow) :
    (F.change c).pair x y = F.pair (c.A.vecMul x) (c.A.vecMul y) := by
  rw [pair_apply, pair_apply, h.score_change c ha, pullW_crossW]

theorem score_change_div (d : AllDiv t) (W : Width) :
    (F.change c).score W = F.score (pullW c.A W) :=
  h.score_change c (c.subst.roundSubst d c.shape.1).adj W

theorem pair_change_div (d : AllDiv t) (x y : MarkRow) :
    (F.change c).pair x y = F.pair (c.A.vecMul x) (c.A.vecMul y) :=
  h.pair_change c (c.subst.roundSubst d c.shape.1).adj x y

end general

theorem score_shift (ht : GoodWidthIn s T) : (F.shift ht).score = F.score :=
  LinearMap.ext fun W =>
    (h.score_change (.shift ht) RoundSubst.proj.adj W).trans (by
      rw [WidthAffine.shift_A, pullW_proj, score_restrict])

theorem score_subst (hb : RoundSubst B) (hs : B.On t s) (W : Width) :
    (F.subst hb hs).score W = F.score (pullW B W) :=
  h.score_change (.linear hb hs) hb.adj W

theorem pair_subst (hb : RoundSubst B) (hs : B.On t s) (x y : MarkRow) :
    (F.subst hb hs).pair x y = F.pair (B.vecMul x) (B.vecMul y) :=
  h.pair_change (.linear hb hs) hb.adj x y

theorem score_shrink (ht : t ⊆ s) (W : Width) :
    (F.shrink ht).score W = F.score (W.restrict t t) :=
  (h.score_change (.incl ht) RoundSubst.proj.adj W).trans (by
    rw [WidthAffine.incl_A, pullW_proj])

theorem agree_shrink (ht : t ⊆ s) : (F.shrink ht).Agree F t where
  score hw := by rw [h.score_shrink, hw.restrict_eq]

variable (ρ : RenameEq s t f)

theorem score_rename (W : Width) :
    (F.rename ρ).score W = F.score (pullW (graphW s f).adj W) :=
  h.score_change ρ.affine ρ.roundSubst_adj.adj W

theorem score_rename_pull (W : Width) :
    (F.rename ρ).score (pullW (graphW s f) W) = F.score W := by
  rw [h.score_rename, pullW_pullW, ρ.mul_adj, pullW_proj, score_restrict]

theorem pair_rename (x y : MarkRow) :
    (F.rename ρ).pair x y =
      F.pair ((graphW s f).adj.vecMul x) ((graphW s f).adj.vecMul y) :=
  h.pair_change ρ.affine ρ.roundSubst_adj.adj x y

theorem pair_rename_axis {i j} (hi : i ∈ s) (hj : j ∈ s) :
    (F.rename ρ).pair (f i).row (f j).row = F.pair i.row j.row := by
  rw [h.pair_rename, ρ.adj_row hi, ρ.adj_row hj]

end Exact
end OAI.NumberTheory.BSD.BLex
