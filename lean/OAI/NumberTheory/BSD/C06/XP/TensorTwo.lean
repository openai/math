module

public import OAI.NumberTheory.BSD.C06.XP.RelDefs
public import OAI.NumberTheory.BSD.C06.XP.Base
public import OAI.NumberTheory.BSD.C06.Lex.Tensor
public import OAI.NumberTheory.BSD.Cat.PairExtra

/-!
# Tensor a binary external product with coefficients

`x.tensLeft A B` is the XP witnessing that the external product
of `F.tensLeft A` with `G.tensLeft B` can be taken to be
`H.tensLeft (A ⊗ₒ B)`, via middle-four interchange. Similarly,

* `tensRight` puts the coefficients on the right.
* Variants subscripted ₁ or ₂ have only one coefficient (acting on
  that input, and on the output).

These are all `x.pushPair` by the evident pairing. Formulas on
`iso` (definitional), `via` and `base`. Compatibility with
`IsMap` (including maps of coefficients) and `Rel`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.LexMod.XP₂
open ShaFiniteness Stage AG

variable {C D : Stage} [C.Tensor] [D.Tensor]
  {S₁ S₂ T : LexChart} {p : AG.Hom T.X S₁.X} {q : AG.Hom T.X S₂.X}
  {F F' : LexMod S₁ C} {G G' : LexMod S₂ C} {H H' : LexMod T C}
  {F₂ : LexMod S₁ D} {G₂ : LexMod S₂ D} {H₂ : LexMod T D}
  {x : XP₂ p q F G H} {x' : XP₂ p q F' G' H'} {y : XP₂ p q F₂ G₂ H₂}
  {f : F.Hom F'} {g : G.Hom G'} {h : H.Hom H'}

private theorem via_formula
    (x : XP₂ p q F G H) {P L R : AddFun C D} [P.LExact] [L.LExact] [R.LExact]
    (d : P.Pairing L R)
    (U : S₁.Obj) (V : S₂.Obj) (W : T.Obj)
    (e : W.vb ≃ᵥ (U.vb.pull p).tensor (V.vb.pull q)) :
    (x.pushPair d).via U V W e =
      (P.mapIso (x.via U V W e)).trans (d.iso _ _) := by
  rw [via, pushPair_iso, via, AddFun.mapIso_trans, Obj.Iso.trans_assoc]
  rfl

local instance rightExact_TensorTwo (A : C.Obj) [ha : A.tensLeft.Exact] : A.tensRight.Exact :=
  Obj.Flat.rightExact ha

variable {P : AddFun C D} [P.LExact] [P.Monoidal]
  {l : Link P F F₂} {r : Link P G G₂} {m : Link P H H₂}
  {A B A' B' : C.Obj} {A₂ B₂ : D.Obj}
  [A.tensLeft.Exact] [B.tensLeft.Exact] [A'.tensLeft.Exact] [B'.tensLeft.Exact]
  [A₂.tensLeft.Exact] [B₂.tensLeft.Exact]
  {U : S₁.Obj} {V : S₂.Obj} {W : T.Obj}

section
variable (x A B U V W)

def tensLeft :
    XP₂ p q (F.tensLeft A) (G.tensLeft B) (H.tensLeft (A ⊗ₒ B)) :=
  x.pushPair (.tensBothLeft A B)

theorem tensLeft_iso :
    (x.tensLeft A B).iso U V =
      ((Obj.Iso.refl (A ⊗ₒ B)).tens (x.iso U V)).trans
        (Obj.interchange A B (F.obj U) (G.obj V)) := rfl

theorem tensLeft_via (e : W.vb ≃ᵥ (U.vb.pull p).tensor (V.vb.pull q)) :
    (x.tensLeft A B).via U V W e =
      ((Obj.Iso.refl (A ⊗ₒ B)).tens (x.via U V W e)).trans
        (Obj.interchange A B (F.obj U) (G.obj V)) :=
  via_formula x (.tensBothLeft A B) _ _ _ _

theorem tensLeft_base :
    (x.tensLeft A B).base =
      ((Obj.Iso.refl (A ⊗ₒ B)).tens x.base).trans
        (Obj.interchange A B F.base G.base) :=
  x.tensLeft_via A B _ _ _ _

end

theorem IsMap.tensLeft (hm : x.IsMap x' f g h) (a : A ⟶ₒ A') (b : B ⟶ₒ B') :
    (x.tensLeft A B).IsMap (x'.tensLeft A' B')
      (f.tensLeft a) (g.tensLeft b) (h.tensLeft (a ⊗ₕ b)) :=
  fun U V =>
    (((Sq.vid (a ⊗ₕ b)).tens (Sq.mk (hm U V))).vert
      (Obj.interchange_sq a b (f.app U) (g.app V))).w

@[xfer] theorem Rel.tensLeft (hr : Rel l r m x y) (a : P.Link A A₂) (b : P.Link B B₂) :
    Rel (l.tensLeft a) (r.tensLeft b) (m.tensLeft (a.tens b))
      (x.tensLeft A B) (y.tensLeft A₂ B₂) :=
  fun U V =>
    ((a.tens b).rel_refl.tens (hr U V)).trans
      (AddFun.Link.rel_interchange a b (l.link U) (r.link V))

section
variable (x A B U V W)

def tensRight :
    XP₂ p q (F.tensRight A) (G.tensRight B) (H.tensRight (A ⊗ₒ B)) :=
  x.pushPair (.tensBothRight A B)

theorem tensRight_iso :
    (x.tensRight A B).iso U V =
      ((x.iso U V).tens (Obj.Iso.refl (A ⊗ₒ B))).trans
        (Obj.interchange (F.obj U) (G.obj V) A B) := rfl

theorem tensRight_via (e : W.vb ≃ᵥ (U.vb.pull p).tensor (V.vb.pull q)) :
    (x.tensRight A B).via U V W e =
      ((x.via U V W e).tens (Obj.Iso.refl (A ⊗ₒ B))).trans
        (Obj.interchange (F.obj U) (G.obj V) A B) :=
  via_formula x (.tensBothRight A B) _ _ _ _

theorem tensRight_base :
    (x.tensRight A B).base =
      (x.base.tens (Obj.Iso.refl (A ⊗ₒ B))).trans
        (Obj.interchange F.base G.base A B) :=
  x.tensRight_via A B _ _ _ _

end

theorem IsMap.tensRight (hm : x.IsMap x' f g h) (a : A ⟶ₒ A') (b : B ⟶ₒ B') :
    (x.tensRight A B).IsMap (x'.tensRight A' B')
      (f.tensRight a) (g.tensRight b) (h.tensRight (a ⊗ₕ b)) :=
  fun U V =>
    (((Sq.mk (hm U V)).tens (Sq.vid (a ⊗ₕ b))).vert
      (Obj.interchange_sq (f.app U) (g.app V) a b)).w

@[xfer] theorem Rel.tensRight (hr : Rel l r m x y) (a : P.Link A A₂) (b : P.Link B B₂) :
    Rel (l.tensRight a) (r.tensRight b) (m.tensRight (a.tens b))
      (x.tensRight A B) (y.tensRight A₂ B₂) :=
  fun U V =>
    ((hr U V).tens (a.tens b).rel_refl).trans
      (AddFun.Link.rel_interchange (l.link U) (r.link V) a b)

section
variable (x A U V W)

def tensLeft₁ :
    XP₂ p q (F.tensLeft A) G (H.tensLeft A) :=
  x.pushPair (.tensLeft A)

theorem tensLeft₁_iso :
    (x.tensLeft₁ A).iso U V =
      ((Obj.Iso.refl A).tens (x.iso U V)).trans
        (Obj.assoc A (F.obj U) (G.obj V)).symm := rfl

theorem tensLeft₁_via (e : W.vb ≃ᵥ (U.vb.pull p).tensor (V.vb.pull q)) :
    (x.tensLeft₁ A).via U V W e =
      ((Obj.Iso.refl A).tens (x.via U V W e)).trans
        (Obj.assoc A (F.obj U) (G.obj V)).symm :=
  via_formula x (.tensLeft A) _ _ _ _

theorem tensLeft₁_base :
    (x.tensLeft₁ A).base =
      ((Obj.Iso.refl A).tens x.base).trans
        (Obj.assoc A F.base G.base).symm :=
  x.tensLeft₁_via A _ _ _ _

end

theorem IsMap.tensLeft₁ (hm : x.IsMap x' f g h) (a : A ⟶ₒ A') :
    (x.tensLeft₁ A).IsMap (x'.tensLeft₁ A')
      (f.tensLeft a) g (h.tensLeft a) :=
  fun U V =>
    (((Sq.vid a).tens (Sq.mk (hm U V))).vert
      (Obj.assoc_sq a (f.app U) (g.app V)).vinv).w

@[xfer] theorem Rel.tensLeft₁ (hr : Rel l r m x y) (a : P.Link A A₂) :
    Rel (l.tensLeft a) r (m.tensLeft a)
      (x.tensLeft₁ A) (y.tensLeft₁ A₂) :=
  fun U V =>
    (a.rel_refl.tens (hr U V)).trans
      (AddFun.Link.rel_assoc a (l.link U) (r.link V)).symm

section
variable (x B U V W)

def tensRight₂ :
    XP₂ p q F (G.tensRight B) (H.tensRight B) :=
  x.pushPair (.tensRightSecond B)

theorem tensRight₂_iso :
    (x.tensRight₂ B).iso U V =
      ((x.iso U V).tens (Obj.Iso.refl B)).trans
        (Obj.assoc (F.obj U) (G.obj V) B) := rfl

theorem tensRight₂_via (e : W.vb ≃ᵥ (U.vb.pull p).tensor (V.vb.pull q)) :
    (x.tensRight₂ B).via U V W e =
      ((x.via U V W e).tens (Obj.Iso.refl B)).trans
        (Obj.assoc (F.obj U) (G.obj V) B) :=
  via_formula x (.tensRightSecond B) _ _ _ _

theorem tensRight₂_base :
    (x.tensRight₂ B).base =
      (x.base.tens (Obj.Iso.refl B)).trans
        (Obj.assoc F.base G.base B) :=
  x.tensRight₂_via B _ _ _ _

end

theorem IsMap.tensRight₂ (hm : x.IsMap x' f g h) (b : B ⟶ₒ B') :
    (x.tensRight₂ B).IsMap (x'.tensRight₂ B')
      f (g.tensRight b) (h.tensRight b) :=
  fun U V =>
    (((Sq.mk (hm U V)).tens (Sq.vid b)).vert
      (Obj.assoc_sq (f.app U) (g.app V) b)).w

@[xfer] theorem Rel.tensRight₂ (hr : Rel l r m x y) (b : P.Link B B₂) :
    Rel l (r.tensRight b) (m.tensRight b)
      (x.tensRight₂ B) (y.tensRight₂ B₂) :=
  fun U V =>
    ((hr U V).tens b.rel_refl).trans
      (AddFun.Link.rel_assoc (l.link U) (r.link V) b)

section
variable (x B U V W)

def tensLeft₂ :
    XP₂ p q F (G.tensLeft B) (H.tensLeft B) :=
  x.pushPair (.tensLeftSecond B)

theorem tensLeft₂_iso :
    (x.tensLeft₂ B).iso U V =
      ((Obj.Iso.refl B).tens (x.iso U V)).trans
        (Obj.exchangeLeft B (F.obj U) (G.obj V)) := rfl

theorem tensLeft₂_via (e : W.vb ≃ᵥ (U.vb.pull p).tensor (V.vb.pull q)) :
    (x.tensLeft₂ B).via U V W e =
      ((Obj.Iso.refl B).tens (x.via U V W e)).trans
        (Obj.exchangeLeft B (F.obj U) (G.obj V)) :=
  via_formula x (.tensLeftSecond B) _ _ _ _

theorem tensLeft₂_base :
    (x.tensLeft₂ B).base =
      ((Obj.Iso.refl B).tens x.base).trans
        (Obj.exchangeLeft B F.base G.base) :=
  x.tensLeft₂_via B _ _ _ _

end

theorem IsMap.tensLeft₂ (hm : x.IsMap x' f g h) (b : B ⟶ₒ B') :
    (x.tensLeft₂ B).IsMap (x'.tensLeft₂ B')
      f (g.tensLeft b) (h.tensLeft b) :=
  fun U V =>
    (((Sq.vid b).tens (Sq.mk (hm U V))).vert
      (Obj.exchangeLeft_sq b (f.app U) (g.app V))).w

@[xfer] theorem Rel.tensLeft₂ (hr : Rel l r m x y) (b : P.Link B B₂) :
    Rel l (r.tensLeft b) (m.tensLeft b)
      (x.tensLeft₂ B) (y.tensLeft₂ B₂) :=
  fun U V =>
    (b.rel_refl.tens (hr U V)).trans
      (AddFun.Link.rel_exchangeLeft b (l.link U) (r.link V))

section
variable (x A U V W)

def tensRight₁ :
    XP₂ p q (F.tensRight A) G (H.tensRight A) :=
  x.pushPair (.tensRightFirst A)

theorem tensRight₁_iso :
    (x.tensRight₁ A).iso U V =
      ((x.iso U V).tens (Obj.Iso.refl A)).trans
        (Obj.exchangeRight (F.obj U) (G.obj V) A) := rfl

theorem tensRight₁_via (e : W.vb ≃ᵥ (U.vb.pull p).tensor (V.vb.pull q)) :
    (x.tensRight₁ A).via U V W e =
      ((x.via U V W e).tens (Obj.Iso.refl A)).trans
        (Obj.exchangeRight (F.obj U) (G.obj V) A) :=
  via_formula x (.tensRightFirst A) _ _ _ _

theorem tensRight₁_base :
    (x.tensRight₁ A).base =
      (x.base.tens (Obj.Iso.refl A)).trans
        (Obj.exchangeRight F.base G.base A) :=
  x.tensRight₁_via A _ _ _ _

end

theorem IsMap.tensRight₁ (hm : x.IsMap x' f g h) (a : A ⟶ₒ A') :
    (x.tensRight₁ A).IsMap (x'.tensRight₁ A')
      (f.tensRight a) g (h.tensRight a) :=
  fun U V =>
    (((Sq.mk (hm U V)).tens (Sq.vid a)).vert
      (Obj.exchangeRight_sq (f.app U) (g.app V) a)).w

@[xfer] theorem Rel.tensRight₁ (hr : Rel l r m x y) (a : P.Link A A₂) :
    Rel (l.tensRight a) r (m.tensRight a)
      (x.tensRight₁ A) (y.tensRight₁ A₂) :=
  fun U V =>
    ((hr U V).tens a.rel_refl).trans
      (AddFun.Link.rel_exchangeRight (l.link U) (r.link V) a)

end OAI.NumberTheory.BSD.LexMod.XP₂
