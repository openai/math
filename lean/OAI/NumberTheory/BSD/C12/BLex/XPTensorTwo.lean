module

public import OAI.NumberTheory.BSD.C03.TensorExchange
public import OAI.NumberTheory.BSD.C06.XP.TensorTwo
public import OAI.NumberTheory.BSD.C12.BLex.XPBasic
public import OAI.NumberTheory.BSD.C12.BLex.Tensor

/-!
# Tensor coefficients for a binary external product of bundle families

Strict on both projections. See `OAI.NumberTheory.BSD.C06.XP.TensorTwo`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.BLex.XP₂
open AC AG

variable {C : AC} [C.Tensor]
  {S₁ S₂ T : LexChart} {p : AG.Hom T.X S₁.X} {q : AG.Hom T.X S₂.X}
  {F F' : BLex S₁ C} {G G' : BLex S₂ C} {H H' : BLex T C}
  {x : XP₂ p q F G H} {x' : XP₂ p q F' G' H'}
  {f : F.Hom F'} {g : G.Hom G'} {h : H.Hom H'}
  {A B A' B' : C.Bundle}
  {U : S₁.Obj} {V : S₂.Obj} {W : T.Obj}

section
variable (x A B U V W)

def tensLeft :
    XP₂ p q (F.tensLeft A) (G.tensLeft B) (H.tensLeft (A ⊗ᵦ B)) where
  over := x.over.tensLeft A.obj B.obj
  gen := x.gen.tensLeft A.fiber B.fiber
  comm := x.comm.tensLeft A.link B.link

@[simp] theorem tensLeft_over : (x.tensLeft A B).over = x.over.tensLeft A.obj B.obj := rfl
@[simp] theorem tensLeft_gen : (x.tensLeft A B).gen = x.gen.tensLeft A.fiber B.fiber := rfl

theorem tensLeft_iso :
    (x.tensLeft A B).iso U V =
      ((Bundle.Iso.refl (A ⊗ᵦ B)).tens (x.iso U V)).trans
        (Bundle.interchange A B (F.obj U) (G.obj V)) := rfl

theorem tensLeft_via (e : W.vb ≃ᵥ (U.vb.pull p).tensor (V.vb.pull q)) :
    (x.tensLeft A B).via U V W e =
      ((Bundle.Iso.refl (A ⊗ᵦ B)).tens (x.via U V W e)).trans
        (Bundle.interchange A B (F.obj U) (G.obj V)) :=
  Bundle.Iso.ext (x.over.tensLeft_via A.obj B.obj _ _ _ _)

theorem tensLeft_base :
    (x.tensLeft A B).base =
      ((Bundle.Iso.refl (A ⊗ᵦ B)).tens x.base).trans
        (Bundle.interchange A B F.base G.base) :=
  Bundle.Iso.ext (x.over.tensLeft_base A.obj B.obj)

end

theorem IsMap.tensLeft (hm : x.IsMap x' f g h) (a : A ⟶ᵦ A') (b : B ⟶ᵦ B') :
    (x.tensLeft A B).IsMap (x'.tensLeft A' B')
      (f.tensLeft a) (g.tensLeft b) (h.tensLeft (a ⊗ₕᵦ b)) :=
  hm.over.tensLeft a.obj b.obj

section
variable (x A B U V W)

def tensRight :
    XP₂ p q (F.tensRight A) (G.tensRight B) (H.tensRight (A ⊗ᵦ B)) where
  over := x.over.tensRight A.obj B.obj
  gen := x.gen.tensRight A.fiber B.fiber
  comm := x.comm.tensRight A.link B.link

@[simp] theorem tensRight_over : (x.tensRight A B).over = x.over.tensRight A.obj B.obj := rfl
@[simp] theorem tensRight_gen : (x.tensRight A B).gen = x.gen.tensRight A.fiber B.fiber := rfl

theorem tensRight_iso :
    (x.tensRight A B).iso U V =
      ((x.iso U V).tens (Bundle.Iso.refl (A ⊗ᵦ B))).trans
        (Bundle.interchange (F.obj U) (G.obj V) A B) := rfl

theorem tensRight_via (e : W.vb ≃ᵥ (U.vb.pull p).tensor (V.vb.pull q)) :
    (x.tensRight A B).via U V W e =
      ((x.via U V W e).tens (Bundle.Iso.refl (A ⊗ᵦ B))).trans
        (Bundle.interchange (F.obj U) (G.obj V) A B) :=
  Bundle.Iso.ext (x.over.tensRight_via A.obj B.obj _ _ _ _)

theorem tensRight_base :
    (x.tensRight A B).base =
      (x.base.tens (Bundle.Iso.refl (A ⊗ᵦ B))).trans
        (Bundle.interchange F.base G.base A B) :=
  Bundle.Iso.ext (x.over.tensRight_base A.obj B.obj)

end

theorem IsMap.tensRight (hm : x.IsMap x' f g h) (a : A ⟶ᵦ A') (b : B ⟶ᵦ B') :
    (x.tensRight A B).IsMap (x'.tensRight A' B')
      (f.tensRight a) (g.tensRight b) (h.tensRight (a ⊗ₕᵦ b)) :=
  hm.over.tensRight a.obj b.obj

section
variable (x A U V W)

def tensLeft₁ :
    XP₂ p q (F.tensLeft A) G (H.tensLeft A) where
  over := x.over.tensLeft₁ A.obj
  gen := x.gen.tensLeft₁ A.fiber
  comm := x.comm.tensLeft₁ A.link

@[simp] theorem tensLeft₁_over : (x.tensLeft₁ A).over = x.over.tensLeft₁ A.obj := rfl
@[simp] theorem tensLeft₁_gen : (x.tensLeft₁ A).gen = x.gen.tensLeft₁ A.fiber := rfl

theorem tensLeft₁_iso :
    (x.tensLeft₁ A).iso U V =
      ((Bundle.Iso.refl A).tens (x.iso U V)).trans
        (Bundle.assoc A (F.obj U) (G.obj V)).symm := rfl

theorem tensLeft₁_via (e : W.vb ≃ᵥ (U.vb.pull p).tensor (V.vb.pull q)) :
    (x.tensLeft₁ A).via U V W e =
      ((Bundle.Iso.refl A).tens (x.via U V W e)).trans
        (Bundle.assoc A (F.obj U) (G.obj V)).symm :=
  Bundle.Iso.ext (x.over.tensLeft₁_via A.obj _ _ _ _)

theorem tensLeft₁_base :
    (x.tensLeft₁ A).base =
      ((Bundle.Iso.refl A).tens x.base).trans
        (Bundle.assoc A F.base G.base).symm :=
  Bundle.Iso.ext (x.over.tensLeft₁_base A.obj)

end

theorem IsMap.tensLeft₁ (hm : x.IsMap x' f g h) (a : A ⟶ᵦ A') :
    (x.tensLeft₁ A).IsMap (x'.tensLeft₁ A')
      (f.tensLeft a) g (h.tensLeft a) :=
  hm.over.tensLeft₁ a.obj

section
variable (x B U V W)

def tensRight₂ :
    XP₂ p q F (G.tensRight B) (H.tensRight B) where
  over := x.over.tensRight₂ B.obj
  gen := x.gen.tensRight₂ B.fiber
  comm := x.comm.tensRight₂ B.link

@[simp] theorem tensRight₂_over : (x.tensRight₂ B).over = x.over.tensRight₂ B.obj := rfl
@[simp] theorem tensRight₂_gen : (x.tensRight₂ B).gen = x.gen.tensRight₂ B.fiber := rfl

theorem tensRight₂_iso :
    (x.tensRight₂ B).iso U V =
      ((x.iso U V).tens (Bundle.Iso.refl B)).trans
        (Bundle.assoc (F.obj U) (G.obj V) B) := rfl

theorem tensRight₂_via (e : W.vb ≃ᵥ (U.vb.pull p).tensor (V.vb.pull q)) :
    (x.tensRight₂ B).via U V W e =
      ((x.via U V W e).tens (Bundle.Iso.refl B)).trans
        (Bundle.assoc (F.obj U) (G.obj V) B) :=
  Bundle.Iso.ext (x.over.tensRight₂_via B.obj _ _ _ _)

theorem tensRight₂_base :
    (x.tensRight₂ B).base =
      (x.base.tens (Bundle.Iso.refl B)).trans
        (Bundle.assoc F.base G.base B) :=
  Bundle.Iso.ext (x.over.tensRight₂_base B.obj)

end

theorem IsMap.tensRight₂ (hm : x.IsMap x' f g h) (b : B ⟶ᵦ B') :
    (x.tensRight₂ B).IsMap (x'.tensRight₂ B')
      f (g.tensRight b) (h.tensRight b) :=
  hm.over.tensRight₂ b.obj

section
variable (x B U V W)

def tensLeft₂ :
    XP₂ p q F (G.tensLeft B) (H.tensLeft B) where
  over := x.over.tensLeft₂ B.obj
  gen := x.gen.tensLeft₂ B.fiber
  comm := x.comm.tensLeft₂ B.link

@[simp] theorem tensLeft₂_over : (x.tensLeft₂ B).over = x.over.tensLeft₂ B.obj := rfl
@[simp] theorem tensLeft₂_gen : (x.tensLeft₂ B).gen = x.gen.tensLeft₂ B.fiber := rfl

theorem tensLeft₂_iso :
    (x.tensLeft₂ B).iso U V =
      ((Bundle.Iso.refl B).tens (x.iso U V)).trans
        (Bundle.exchangeLeft B (F.obj U) (G.obj V)) := rfl

theorem tensLeft₂_via (e : W.vb ≃ᵥ (U.vb.pull p).tensor (V.vb.pull q)) :
    (x.tensLeft₂ B).via U V W e =
      ((Bundle.Iso.refl B).tens (x.via U V W e)).trans
        (Bundle.exchangeLeft B (F.obj U) (G.obj V)) :=
  Bundle.Iso.ext (x.over.tensLeft₂_via B.obj _ _ _ _)

theorem tensLeft₂_base :
    (x.tensLeft₂ B).base =
      ((Bundle.Iso.refl B).tens x.base).trans
        (Bundle.exchangeLeft B F.base G.base) :=
  Bundle.Iso.ext (x.over.tensLeft₂_base B.obj)

end

theorem IsMap.tensLeft₂ (hm : x.IsMap x' f g h) (b : B ⟶ᵦ B') :
    (x.tensLeft₂ B).IsMap (x'.tensLeft₂ B')
      f (g.tensLeft b) (h.tensLeft b) :=
  hm.over.tensLeft₂ b.obj

section
variable (x A U V W)

def tensRight₁ :
    XP₂ p q (F.tensRight A) G (H.tensRight A) where
  over := x.over.tensRight₁ A.obj
  gen := x.gen.tensRight₁ A.fiber
  comm := x.comm.tensRight₁ A.link

@[simp] theorem tensRight₁_over : (x.tensRight₁ A).over = x.over.tensRight₁ A.obj := rfl
@[simp] theorem tensRight₁_gen : (x.tensRight₁ A).gen = x.gen.tensRight₁ A.fiber := rfl

theorem tensRight₁_iso :
    (x.tensRight₁ A).iso U V =
      ((x.iso U V).tens (Bundle.Iso.refl A)).trans
        (Bundle.exchangeRight (F.obj U) (G.obj V) A) := rfl

theorem tensRight₁_via (e : W.vb ≃ᵥ (U.vb.pull p).tensor (V.vb.pull q)) :
    (x.tensRight₁ A).via U V W e =
      ((x.via U V W e).tens (Bundle.Iso.refl A)).trans
        (Bundle.exchangeRight (F.obj U) (G.obj V) A) :=
  Bundle.Iso.ext (x.over.tensRight₁_via A.obj _ _ _ _)

theorem tensRight₁_base :
    (x.tensRight₁ A).base =
      (x.base.tens (Bundle.Iso.refl A)).trans
        (Bundle.exchangeRight F.base G.base A) :=
  Bundle.Iso.ext (x.over.tensRight₁_base A.obj)

end

theorem IsMap.tensRight₁ (hm : x.IsMap x' f g h) (a : A ⟶ᵦ A') :
    (x.tensRight₁ A).IsMap (x'.tensRight₁ A')
      (f.tensRight a) g (h.tensRight a) :=
  hm.over.tensRight₁ a.obj

end OAI.NumberTheory.BSD.BLex.XP₂
