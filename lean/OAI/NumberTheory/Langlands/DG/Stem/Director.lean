module

import OAI.NumberTheory.Langlands.DG.PostH
public import OAI.NumberTheory.Langlands.DG.UnderlyingFunctor
public import OAI.NumberTheory.Langlands.DG.PiDiagFF
public import OAI.NumberTheory.Langlands.DG.Fibration

/-!
# Evaluating doubly enhanced operations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.Stem

open CategoryTheory DGCat


variable {A B C D E : DGCat.{0}}

namespace Director

abbrev Dir (A B C : DGCat.{0}) := (A ⇉ (B ⇉ C)).Obj

variable (F : Dir A B C)

def plays := F.h ⋙ underlying B C

abbrev item (a : A.Obj) (b : B.Obj) := (F.ob a).ob b

variable {a a' : A.Obj} {b b' : B.Obj}

abbrev itemL (f : a ⟶ a') (b : B.Obj) : item F a b ⟶ item F a' b :=
  atV (F.h.map f) b

abbrev itemR (a : A.Obj) (f : b ⟶ b') : item F a b ⟶ item F a b' :=
  (F.ob a).h.map f

abbrev preL (p : Strict D A) : Dir D B C := F.comp p.enh

abbrev preR (p : Strict D B) : Dir A D C :=
  (((p.enh.pre C).post _).obj F)

abbrev post (p : Strict C D) : Dir A B D :=
  (((p.post _).post _).obj F)

lemma l_preL (p : Strict D A) {x y} (f : x ⟶ y) (b) :
    itemL (preL F p) f b = itemL F (p.h.map f) b := by
  unfold itemL preL
  rw [Obj.comp_h_map,Strict.enh_h_map]

lemma r_preL (p : Strict D A) (x) {b b'} (f : b ⟶ b') :
    itemR (preL F p) x f = itemR F (p.obj x) f := rfl

lemma l_preR (p : Strict D B) (f : a ⟶ a') (b) :
    itemL (preR F p) f b = itemL F f (p.obj b) := by
  unfold itemL preR
  rw [Strict.post_h_map]
  exact atV_pre ..

lemma r_preR (p : Strict D B) (a) {x y} (f : x ⟶ y) :
    itemR (preR F p) a f = itemR F a (p.h.map f) := by
  exact ((F.ob a).comp_h_map p.enh f).trans (congrArg _ (p.enh_h_map f))

lemma l_post (p : Strict C D) (f : a ⟶ a') (b) :
    itemL (post F p) f b = p.h.map (itemL F f b) := by
  unfold itemL post
  rw [Strict.post_h_map]
  exact atV_post ..

lemma r_post (p : Strict C D) (a) (f : b ⟶ b') :
    itemR (post F p) a f = p.h.map (itemR F a f) :=
  p.post_h_map ..

variable {F} {G : Dir A B C}

def stair (e : F ≅ G) (a b) : item F a b ≅ item G a b :=
  (underlyingIso ((underlyingIso e).app a)).app b

lemma stair_l (e : F ≅ G) (f : a ⟶ a') (b) :
    itemL F f b ≫ (stair e a' b).hom = (stair e a b).hom ≫ itemL G f b := by
  show _ ≫ atV (atV e.hom a') b = atV (atV e.hom a) b ≫ _
  unfold itemL
  rw [← atV_comp, atV_nat, atV_comp]

lemma stair_r (e : F ≅ G) (a) (f : b ⟶ b') :
    itemR F a f ≫ (stair e a b').hom = (stair e a b).hom ≫ itemR G a f :=
  (underlyingIso ((underlyingIso e).app a)).hom.naturality f

abbrev self (A B : DGCat.{0}) : Dir (A ⇉ B) A B :=
  (Strict.id _).enh

lemma l_self {X Y : (A ⇉ B).Obj} (f : X ⟶ Y) (a) :
    itemL (self A B) f a = atV f a := by
  exact congrArg (fun g => atV g a) (((Strict.id _).enh_h_map f).trans (Strict.id_h_map ..))


end Director
end OAI.NumberTheory.Langlands.DG.Stem
