module
public import OAI.NumberTheory.BSD.C06.XP.Good
import OAI.NumberTheory.BSD.C06.Lex.Scalars
public import OAI.NumberTheory.BSD.C12.Test.Defs
public import OAI.NumberTheory.BSD.C06.Lex.WidthMove
import OAI.NumberTheory.BSD.C06.Lex.WidthPush
public import OAI.NumberTheory.BSD.C06.Lex.Tensor
public import OAI.NumberTheory.BSD.C06.XP.BoxOK
public import OAI.NumberTheory.BSD.FParts

/-!
# Regularity shortcuts

`Regular k` means linear and good somewhere.
-/

-- avoid slow module instance synthesis on Kalg
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

public noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage OAI.NumberTheory.RankCircuits.EC
namespace OAI.NumberTheory.BSD

variable {E : Geo} {C D : Stage} [C.Tensor] [D.Tensor]
  {k : C.KLin Kalg} {l : D.KLin Kalg}
  {s t u : Scope}
  {F F' : LexMod (widthChart E s) C} {G : LexMod (widthChart E t) C}

namespace LexMod

theorem Iso.regular (e : F.Iso F') (h : F.Regular k) :
    F'.Regular k :=
  ⟨e.isLinear h.linear, e.hasGood h.hasGood⟩

theorem Regular.iso (h : F.Regular k) (e : F.Iso F') :
    F'.Regular k := e.regular h

theorem Regular.push (h : F.Regular k)
    {f : AddFun C D} [f.LExact] [f.RExact]
    (lin : f.Linear k.toScalars l.toScalars) :
    (F.push f).Regular l :=
  ⟨h.linear.push lin, h.hasGood.push f⟩

theorem Link.regular_of {f : AddFun C D} [f.LExact] [f.RExact]
    {H : LexMod (widthChart E s) D} (x : Link f F H)
    (h : F.Regular k) (lin : f.Linear k.toScalars l.toScalars) :
    H.Regular l :=
  Iso.regular x (h.push lin)

theorem Regular.tensLeft (h : F.Regular k) (X : C.Obj) [X.tensLeft.Exact] :
    (F.tensLeft X).Regular k :=
  ⟨h.linear.tensLeft X, h.hasGood.push _⟩

theorem Regular.tensRight (h : F.Regular k) (X : C.Obj) [hx : X.tensLeft.Exact] :
    (F.tensRight X).Regular k :=
  haveI := Obj.Flat.rightExact hx
  ⟨h.linear.tensRight X, h.hasGood.push _⟩

theorem ChangeGood.regular {c : WidthAffine t s} {W}
    (ch : F.ChangeGood c W) (lin : F.IsLinear k.toScalars) :
    F.Regular k :=
  ⟨lin, ch.hasGood⟩

section
variable [AG.stage.GradeAPI]

theorem ChangeGood.change_regular {c : WidthAffine t s} {W}
    (ch : F.ChangeGood c W) (lin : F.IsLinear k.toScalars) :
    (F.change c).Regular k :=
  ⟨lin.pre (c.isLinear_pre E), ch.change_good.hasGood⟩

theorem Regular.change (h : F.Regular k) {c : WidthAffine t s} {W}
    (ch : F.ChangeGood c W) : (F.change c).Regular k :=
  ch.change_regular h.linear

theorem Regular.shift (h : F.Regular k) {W}
    (hw : GoodWidthIn s W) :
    (F.shift hw).Regular k := by
  obtain ⟨U,hU⟩ := h.hasGood
  have g : F.Good (U - W + W) := by rwa [sub_add_cancel]
  exact h.change (g.changeGood_shift hw)

end

variable [XPStageAPI] [XPAPI]

theorem Regular.canBox [C.TensorFlat] (h : F.Regular k) (h' : G.Regular k)
    (p : FParts₂ s t u) :
    CanBox₂ u F G :=
  p.canBox k h.linear h'.linear (fun _ => Obj.flat _) (fun _ => Obj.flat _)

abbrev Regular.isBox [C.TensorFlat] (h : F.Regular k) (h' : G.Regular k)
    (p : FParts₂ s t u) :
    IsBox₂ F G (F.box u G) :=
  (h.canBox h' p).isBox

variable [AG.stage.GradeAPI]

theorem XP₂.regular {H : LexMod (widthChart E u) C}
    (x : IsBox₂ F G H) (p : FParts₂ s t u)
    (l : F.Regular k) (r : G.Regular k) : H.Regular k :=
  ⟨x.isLinear_left (p.boxOK E) l.linear, x.hasGood p l.hasGood r.hasGood⟩

theorem Regular.box [C.TensorFlat] (h : F.Regular k) (h' : G.Regular k)
    (p : FParts₂ s t u) : (F.box u G).Regular k :=
  (h.isBox h' p).regular p h h'

end LexMod

namespace Probes.Good

open EP LexMod

variable [C.TensorFlat] [XPStageAPI] [XPAPI]
  {P : Probes E C} (h : P.Good k)
  {x y z : Test} (d : Disjoint x.scope y.scope)
  (e : Disjoint (x.scope ∪ y.scope) z.scope)

abbrev isBox_two :
    IsBox₂ (P.one x) (P.one y) (P.two x y) :=
  (h.regular x).isBox (h.regular y) (.of_disjoint d)

variable [AG.stage.GradeAPI]
include h d

theorem regular_two : (P.two x y).Regular k :=
  (h.regular x).box (h.regular y) (.of_disjoint d)

abbrev isBox_three : IsBox₂ (P.two x y) (P.one z) (P.three x y z) :=
  (h.regular_two d).isBox (h.regular z) (.of_disjoint e)

include e

theorem regular_three : (P.three x y z).Regular k :=
  (h.regular_two d).box (h.regular z) (.of_disjoint e)

end Probes.Good
end OAI.NumberTheory.BSD
