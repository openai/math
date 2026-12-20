module

public import OAI.NumberTheory.BSD.C12.Gram.Spec
public import OAI.NumberTheory.BSD.C12.BLex.BoxDefs
public import OAI.NumberTheory.BSD.C06.XP.Existence
public import OAI.NumberTheory.BSD.C06.XP.Stage
public import OAI.NumberTheory.BSD.C06.Lex.Cogen
public import OAI.NumberTheory.BSD.AG.Grade.API
public import OAI.NumberTheory.BSD.AG.Pos.Setup
public import OAI.NumberTheory.BSD.AG.Curve.Theta
public import OAI.NumberTheory.BSD.Cat.Neutral.Closure
public import OAI.NumberTheory.BSD.FParts

import OAI.NumberTheory.BSD.C12.BLex.Split
import OAI.NumberTheory.BSD.C12.BLex.XPExistence
import OAI.NumberTheory.BSD.C12.Amp.Box
import OAI.NumberTheory.BSD.Cat.Neutral.ClosureN
import OAI.NumberTheory.BSD.C03.NaryStrict

/-!
# Scores of external products

For two exact families on disjoint axes, the score of an external product
agrees on each original block with the old score (provided the other
factor has positive base rank). Lines box to lines, so then agreement
is automatic.

Also record the diagonal partnering criterion as a score criterion
for semistability.
-/

public section

namespace OAI.NumberTheory.BSD.BLex

open RankCircuits.EC (Geo)
open AG AC

variable {A : AC} [A.Tensor]

section

variable {S T U : LexChart}
variable {p : AG.Hom U.X S.X} {q : AG.Hom U.X T.X}
variable {F : BLex S A} {G : BLex T A} {H : BLex U A}
variable (x : XP₂ p q F G H)
include x

theorem XP₂.rank_base : H.base.rank = F.base.rank * G.base.rank := by
  rw [x.base.rank_eq, Bundle.rank_tens]

theorem XP₂.neutral_base [A.Ntensor] (hf : F.base.Neutral) (hg : G.base.Neutral) :
    H.base.Neutral :=
  x.base.neutral_iff.mpr (hf.tens hg)

end

variable {E : Geo} {k : A.KLin Kalg}

section binary

variable {s t u : Scope} {F : BLex (widthChart E s) A} {G : BLex (widthChart E t) A}
variable {H : BLex (widthChart E u) A}

namespace XP₂

variable (x : IsBox₂ F G H) (p : FParts₂ s t u)
include x p

section

variable [LexMod.XPAPI] [LexMod.XPStageAPI]

theorem box_exact (hf : F.Exact) (hg : G.Exact) :
    H.Exact :=
  x.exact (p.boxOK E) hf hg

theorem box_linear (hf : F.IsLinear k) :
    H.IsLinear k :=
  x.isLinear_left (p.boxOK E) hf

theorem line [A.Ntensor] (hf : F.IsLine k) (hg : G.IsLine k) :
    H.IsLine k where
  exact := x.box_exact p hf.exact hg.exact
  linear := x.box_linear p hf.linear
  rank := by rw [x.rank_base, hf.rank, hg.rank, one_mul]
  neutral := x.neutral_base hf.neutral hg.neutral

variable [ScoreAPI] [stage.GradeAPI]

theorem agree_left (hf : F.Exact) (hg : G.Exact) (hpos : 0 < G.base.rank) :
    H.Agree F s := by
  rw [← hg.rank_eval 0] at hpos
  exact ((x.box_exact p hf hg).agree (hf.tensRight (G.eval 0)) p.left (fun _ a => a)
    fun W hw => x.splitTo p W 0 W hw .zero (add_zero W).symm).trans
      (.of_eq (hf.score_tensRight hpos))

theorem agree_right (hf : F.Exact) (hg : G.Exact) (hpos : 0 < F.base.rank) :
    H.Agree G t := by
  rw [← hf.rank_eval 0] at hpos
  exact ((x.box_exact p hf hg).agree (hg.tensLeft (F.eval 0)) p.right (fun _ a => a)
    fun W hw => x.splitTo p 0 W W .zero hw (zero_add W).symm).trans
      (.of_eq (hg.score_tensLeft hpos))

theorem agree_line_left (hf : F.IsLine k) (hg : G.IsLine k) :
    H.Agree F s :=
  x.agree_left p hf.exact hg.exact hg.rank_pos

theorem agree_line_right (hf : F.IsLine k) (hg : G.IsLine k) :
    H.Agree G t :=
  x.agree_right p hf.exact hg.exact hf.rank_pos

variable [A.Ntensor] [stage.SetupAPI] [Curve.CubeAPI]

/-- Each axis has a score-null difference with some spectator row. -/
theorem semi_of_partner (hf : F.IsLine k) (hg : G.IsLine k) (hd : AllDiv s)
    (hp : ∀ i ∈ s, ∃ v, GoodRowIn t i.color v ∧ H.score (FMat.outer (i.row - v)) = 0)
    {W} (hw : GoodWidthIn s W) :
    (F.eval W).Semistable (F.score W) := by
  apply (Bundle.residual_eq_zero_iff _ _ (by rw [hf.mass_eval hw, hf.rank_eval, mul_one])).mp
  have h := x.line p hf hg
  refine x.residual_of_partner h.exact h.rank_pos h.neutral.residual_eq
    p.left p.right hd ?_ W
  intro i hi
  obtain ⟨v, hv, hz⟩ := hp i hi
  have hm := ((GoodRowIn.axis (p.left hi) rfl (hd hi)).sub (hv.mono p.right)).outer
  exact ⟨v, hv, by rw [h.mass_eval hm, h.mass, hz]⟩

end
end XP₂

namespace IsLine

variable [LexMod.XPAPI] [LexMod.XPStageAPI] [LexCogenAPI]
variable (hf : F.IsLine k) (hg : G.IsLine k) (p : FParts₂ s t u)
include hf hg p

theorem canBox : CanBox₂ u F G :=
  p.canBBox k hf.linear hg.linear

theorem box [A.Ntensor] : (F.box u G).IsLine k :=
  (hf.canBox hg p).isBox.line p hf hg

variable [ScoreAPI] [stage.GradeAPI]

theorem box_agree_left : (F.box u G).Agree F s :=
  (hf.canBox hg p).isBox.agree_line_left p hf hg

theorem box_agree_right : (F.box u G).Agree G t :=
  (hf.canBox hg p).isBox.agree_line_right p hf hg

end IsLine
end binary

/-! ### Boxes of lines: also n-ary -/

section

variable {ι : Type} [Finite ι] {S : ι → LexChart} {U : LexChart}
variable {p : ∀ i, AG.Hom U.X (S i).X}
variable {F : ∀ i, BLex (S i) A} {H : BLex U A}
variable (x : XP p F H)
include x

theorem XP.rank_base [Fintype ι] : H.base.rank = ∏ i, (F i).base.rank := by
  rw [x.base.rank_eq, Bundle.rank_tensor]

theorem XP.neutral_base [A.Ntensor] (hf : ∀ i, (F i).base.Neutral) :
    H.base.Neutral :=
  x.base.neutral_iff.mpr (.tensor hf)

end

variable {ι : Type} [Finite ι] {s : ι → Scope} {u : Scope}
variable {F : ∀ i, BLex (widthChart E (s i)) A} {H : BLex (widthChart E u) A}
variable [LexMod.XPAPI] [LexMod.XPStageAPI]

namespace XP

variable (x : IsBox F H) (p : FParts s u)
include x p

theorem box_exact (hf : ∀ i, (F i).Exact) : H.Exact :=
  x.exact (p.boxOK E) hf

theorem box_linear [Nonempty ι] (hf : ∀ i, (F i).IsLinear k) : H.IsLinear k :=
  x.isLinear (p.boxOK E) hf

variable [A.Ntensor]

theorem line_of_linear (hf : ∀ i, (F i).IsLine k) (hl : H.IsLinear k) :
    H.IsLine k where
  exact := x.box_exact p fun i => (hf i).exact
  linear := hl
  rank := by
    let := Fintype.ofFinite ι
    rw [x.rank_base]
    exact Finset.prod_eq_one fun i _ => (hf i).rank
  neutral := x.neutral_base fun i => (hf i).neutral

theorem line [Nonempty ι] (hf : ∀ i, (F i).IsLine k) :
    H.IsLine k :=
  x.line_of_linear p hf (x.box_linear p fun i => (hf i).linear)

end XP

theorem IsLine.boxes [LexCogenAPI] [A.Ntensor] (hf : ∀ i, (F i).IsLine k) (p : FParts s u) :
    (boxes k u F).IsLine k :=
  let c := p.canBBox k fun i => (hf i).linear
  c.isBox.line_of_linear p hf c.isLinear

end OAI.NumberTheory.BSD.BLex
