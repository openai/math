module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Obj.Vector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RepBy.RepDay

/-!
# Vectors of representatives
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RepBy
open _root_.CategoryTheory CategoryTheory SharedCat

universe h

variable {P Q R : Type*} [Category.{h} P] [Category.{h} Q] [Category.{h} R]
  [Preadditive P] [Preadditive Q] [Preadditive R]
  [HasVectors P] [HasVectors Q] [HasVectors R]
variable {X X' : Obj P} {Y : Obj Q} {x x' : P} {y : Q}
  {r : RepBy X x} {r' : RepBy X' x'} {s : RepBy Y y}

/-- Correspondence of vectors in a represented object with vectors of the representative. -/
def RelVec (r : RepBy X x) (u : Vec X) (v : Vec x) : Prop :=
  (refl (vunit P)).Rel r u.hom v.hom

namespace RelVec

variable {u u' : Vec X} {v v' : Vec x}

lemma hom (h : r.RelVec u v) :
    (RepBy.refl (vunit P)).Rel r u.hom v.hom := h

lemma one (P : Type*) [Category.{h} P] [Preadditive P] [HasVectors P] :
    (refl (vunit P)).RelVec Vec.one Vec.one :=
  Rel.id _

lemma refl (v : Vec x) :
    (refl x).RelVec (Vec.push (reps P) v) v :=
  Rel.refl _

lemma ap {f : X ⟶ X'} {a : x ⟶ x'}
    (hu : r.RelVec u v) (hf : r.Rel r' f a) :
    r'.RelVec (u.ap f) (v.ap a) :=
  hu.hom.comp hf

lemma inject (h : r.RelVec u v) (h' : r.RelVec u' v) : u = u' :=
  Vec.ext (h.hom.inject h'.hom)

lemma unique (h : r.RelVec u v) (h' : r.RelVec u v') : v = v' :=
  Vec.ext (h.hom.unique h'.hom)

lemma eq (h : r.RelVec u v) (h' : r.RelVec u' v') (e : v = v') : u = u' :=
  h.inject (e.symm ▸ h')

lemma push (F : P ⥤ Q) [F.Additive] [Vec.Push F]
    (h : r.RelVec u v) :
    (r.change F).RelVec (Vec.push (Obj.change F) u) (Vec.push F v) := by
  rw [RelVec, Vec.hom_push, Vec.hom_push]
  refine Rel.comp ?_ (h.hom.change F)
  exact Rel.refl _

lemma prod (μ : BiAdd P Q R) [Vec.Prod μ] {t : Vec Y} {w : Vec y}
    (h : r.RelVec u v) (k : s.RelVec t w) :
    (r.day s μ).RelVec (Vec.prod μ.day u t) (Vec.prod μ v w) := by
  rw [RelVec, Vec.hom_prod, Vec.hom_prod]
  refine Rel.comp ?_ (h.hom.day μ k.hom)
  rw [day_left_refl]
  exact Rel.refl _

end RelVec

noncomputable def sendVec (r : RepBy X x) (u : Vec X) : Vec x :=
  Vec.mk ((refl (vunit P)).send r u.hom)

noncomputable def backVec (r : RepBy X x) (v : Vec x) : Vec X :=
  Vec.mk ((refl (vunit P)).back r v.hom)

lemma rel_sendVec (r : RepBy X x) (u : Vec X) : r.RelVec u (r.sendVec u) :=
  rel_send ..

lemma rel_backVec (r : RepBy X x) (v : Vec x) : r.RelVec (r.backVec v) v :=
  rel_back ..

lemma RelVec.sendVec {u : Vec X} {v : Vec x} (h : r.RelVec u v) : r.sendVec u = v :=
  (r.rel_sendVec u).unique h

lemma RelVec.backVec {u : Vec X} {v : Vec x} (h : r.RelVec u v) : r.backVec v = u :=
  (r.rel_backVec v).inject h

@[simp] lemma send_backVec (r : RepBy X x) (v : Vec x) :
    r.sendVec (r.backVec v) = v := (r.rel_backVec v).sendVec

@[simp] lemma back_sendVec (r : RepBy X x) (u : Vec X) :
    r.backVec (r.sendVec u) = u := (r.rel_sendVec u).backVec

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RepBy
