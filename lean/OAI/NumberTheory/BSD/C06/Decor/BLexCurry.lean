module

public import OAI.NumberTheory.BSD.C06.Decor.XP
public import OAI.NumberTheory.BSD.C12.BLex.XPBasic
public import OAI.NumberTheory.BSD.C12.BLex.Pre
public import OAI.NumberTheory.BSD.C03.Form.Maps
import OAI.NumberTheory.BSD.C03.Form.TensorMaps

/-!
# Bundle-valued external products: currying and forms

See also `C06.XP.Curry`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD
open AG

variable {S T R : LexChart} {A : AC} [A.Tensor]
variable {p : AG.Hom R.X S.X} {q : AG.Hom R.X T.X}

namespace BLex.XP₂

variable {F F' : BLex S A} {G G' : BLex T A} {H H' : BLex R A}

theorem forms (x : XP₂ p q F G H) :
    x.gen.Forms F.form G.form H.form := by
  intro U V
  have e := (x.iso U V).form_transport
  rw [AC.Bundle.tens_form] at e
  exact e

def ofForms (F : BLex S A) (G : BLex T A) (H : BLex R A)
    (x : LexMod.XP₂ p q F.gen G.gen H.gen)
    (h : x.Forms F.form G.form H.form) : XP₂ p q F G H :=
  ofIso
    (fun U V => AC.Bundle.transportFormIso _ _ (x.iso U V)
      (by rw [AC.Bundle.tens_form]; exact h U V))
    (fun U U' V V' f g => AC.Bundle.Hom.ext_fiber (x.naturality U U' V V' f g))

@[simp] theorem ofForms_gen (x : LexMod.XP₂ p q F.gen G.gen H.gen)
    (h : x.Forms F.form G.form H.form) :
    (ofForms F G H x h).gen = x := rfl

variable (x : XP₂ p q F G H)

local instance evalFlat (F : BLex S A) (U : S.Obj) : (F.over.obj U).tensLeft.Exact :=
  inferInstanceAs (F.obj U).obj.tensLeft.Exact

def fixLeft (U : S.Obj) :
    (H.pre (.fixLeft S T R p q U)).Iso (G.tensLeft (F.obj U)) where
  over := x.over.fixLeft U
  gen := x.gen.fixLeft U
  comm V := (x.iso U V).comm

@[simp] theorem fixLeft_over (U) : (x.fixLeft U).over = x.over.fixLeft U := rfl
@[simp] theorem fixLeft_gen (U) : (x.fixLeft U).gen = x.gen.fixLeft U := rfl
@[simp] theorem fixLeft_app (U V) : (x.fixLeft U).app V = x.iso U V := rfl

def fixRight (V : T.Obj) :
    (H.pre (.fixRight S T R p q V)).Iso (F.tensRight (G.obj V)) where
  over := x.over.fixRight V
  gen := x.gen.fixRight V
  comm U := (x.iso U V).comm

@[simp] theorem fixRight_over (V) : (x.fixRight V).over = x.over.fixRight V := rfl
@[simp] theorem fixRight_gen (V) : (x.fixRight V).gen = x.gen.fixRight V := rfl
@[simp] theorem fixRight_app (V U) : (x.fixRight V).app U = x.iso U V := rfl

def pullLeft : (H.pull S p).Iso (F.tensRight G.base) where
  over := x.over.pullLeft
  gen := x.gen.pullLeft
  comm U := (x.via U T.baseObj (.ofVB _) (U.vb.pull p).tensorUnit.symm).comm

@[simp] theorem pullLeft_over : x.pullLeft.over = x.over.pullLeft := rfl
@[simp] theorem pullLeft_gen : x.pullLeft.gen = x.gen.pullLeft := rfl

theorem pullLeft_app (U) :
    x.pullLeft.app U =
      x.via U T.baseObj (.ofVB (U.vb.pull p)) (U.vb.pull p).tensorUnit.symm := rfl

theorem pullLeft_base : x.pullLeft.base = x.base :=
  AC.Bundle.Iso.ext x.over.pullLeft_base

def pullRight : (H.pull T q).Iso (G.tensLeft F.base) where
  over := x.over.pullRight
  gen := x.gen.pullRight
  comm V := (x.via S.baseObj V (.ofVB _) (V.vb.pull q).unitTensor.symm).comm

@[simp] theorem pullRight_over : x.pullRight.over = x.over.pullRight := rfl
@[simp] theorem pullRight_gen : x.pullRight.gen = x.gen.pullRight := rfl

theorem pullRight_app (V) :
    x.pullRight.app V =
      x.via S.baseObj V (.ofVB (V.vb.pull q)) (V.vb.pull q).unitTensor.symm := rfl

theorem pullRight_base : x.pullRight.base = x.base :=
  AC.Bundle.Iso.ext x.over.pullRight_base

namespace IsMap

variable {x} {y : XP₂ p q F' G' H'}
variable {f : F.Hom F'} {g : G.Hom G'} {k : H.Hom H'} (h : x.IsMap y f g k)
include h

theorem fixLeft (U) :
    (y.fixLeft U).hom.comp (k.pre (.fixLeft S T R p q U)) =
      (g.tensLeft (f.app U)).comp (x.fixLeft U).hom :=
  Hom.ext (h.over.fixLeft U)

theorem fixRight (V) :
    (y.fixRight V).hom.comp (k.pre (.fixRight S T R p q V)) =
      (f.tensRight (g.app V)).comp (x.fixRight V).hom :=
  Hom.ext (h.over.fixRight V)

theorem pullLeft :
    y.pullLeft.hom.comp (k.pre (.pull S R p)) =
      (f.tensRight g.base).comp x.pullLeft.hom :=
  Hom.ext h.over.pullLeft

theorem pullRight :
    y.pullRight.hom.comp (k.pre (.pull T R q)) =
      (g.tensLeft f.base).comp x.pullRight.hom :=
  Hom.ext h.over.pullRight

end IsMap
end BLex.XP₂

namespace LexMod.XP₂.Forms

variable {F : LexMod S A.G} {G : LexMod T A.G} {H : LexMod R A.G}
variable {m : BLex.Form A F} {n : BLex.Form A G} {o : BLex.Form A H}
variable {x : XP₂ p q F G H}

def toXP (h : x.Forms m n o) : BLex.XP₂ p q m.toBLex n.toBLex o.toBLex :=
  .ofForms _ _ _ x (by simpa only [BLex.Form.toBLex_form] using h)

@[simp] theorem toXP_gen (h : x.Forms m n o) : h.toXP.gen = x := rfl

end LexMod.XP₂.Forms
end OAI.NumberTheory.BSD
