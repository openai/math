module

public import OAI.NumberTheory.Langlands.AG.GD.Basic
public import OAI.NumberTheory.Langlands.AG.Limits

/-!
# Groupoid actions

An equivariant space over the object space has an induced groupoid,
and a morphism down. The construction allows equipping a pullback
or subspace with the induced groupoid.
-/

@[expose] public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.GD

variable {k : Type} [CommRing k]
variable {X Y : Space k}

/-- Action of a groupoid on a space over the object space. -/
structure Action (G : GD X) (f : Y ⟶ X) where
  act {A} (a : G.arr A) (y : Y A) (h : G.src.app a = f.app y) : Y A
  app_act {A} (a : G.arr A) (y : Y A) (h) :
    f.app (act a y h) = G.tgt.app a
  act_map {A B} (φ : A ⟶ B) (a : G.arr A) (y : Y A) (h) :
    act (G.arr.map φ a) (Y.map φ y) (by simp [h]) = Y.map φ (act a y h)
  act_id {A} (x : X A) (y : Y A) (h) : act (G.id.app x) y h = y
  act_comp {A} (a b : G.arr A) (y : Y A) (h) (h' : G.src.app a = f.app y) :
    act (G.comp a b h) y (by simp [h']) = act b (act a y h') (by rw [app_act,h])

namespace Action

attribute [simp] app_act act_map act_id act_comp

variable {G : GD X} {f : Y ⟶ X} (P : G.Action f)

open Space

variable {A : CommAlgCat.{0} k}

lemma act_congr {a b : G.arr A} {x y : Y A} {h h'}
    (e : a = b) (e' : x = y) : P.act a x h = P.act b y h' := by
  cases e; cases e'; rfl

lemma inv_act {a : G.arr A} {y : Y A} {h h'} :
    P.act (G.inv.app a) (P.act a y h) h' = y := by
  rw [← P.act_comp _ _ _ (by simp) h]
  simp

@[ext]
lemma ext {P P' : G.Action f}
    (h : ∀ {A} (a : G.arr A) (y : Y A) h, P.act a y h = P'.act a y h) : P = P' := by
  cases P; cases P'; congr
  funext A a y h'
  exact h a y h'

/-- Action map. -/
def action : pb G.src f ⟶ Y where
  app a := P.act a.val.1 a.val.2 a.2
  naturality _ _ := P.act_map ..

def inverse : pb G.src f ⟶ pb G.src f :=
  pb.lift (pb.fst .. ≫ G.inv) P.action (by ext; simp [action])

lemma link (a b : (pb G.src f) A) (h : P.action.app a = b.val.2) :
    G.tgt.app a.val.1 = G.src.app b.val.1 := by
  rw [b.2, ← h]
  exact (P.app_act ..).symm


/-- Action groupoid. -/
def gd : GD Y where
  arr := pb G.src f
  src := pb.snd ..
  tgt := P.action
  id := pb.lift (f ≫ G.id) (𝟙 _) (by ext; simp)
  inv := P.inverse
  comp a b h := ⟨(G.comp a.val.1 b.val.1 (P.link a b h), a.val.2), by
    simpa only [src_comp] using a.2⟩
  map_comp _ _ _ _ := Subtype.ext (Prod.ext (G.map_comp ..) rfl)
  src_id _ := rfl
  tgt_id _ := P.act_id ..
  src_inv _ := rfl
  tgt_inv _ := P.inv_act
  src_comp _ _ _ := rfl
  tgt_comp a b h := (P.act_comp _ _ _ (P.link a b h) a.2).trans (P.act_congr rfl h)
  id_comp x a h := Subtype.ext (Prod.ext (G.id_comp ..) ((P.act_id _ _ _).symm.trans h))
  comp_id _ _ _ := Subtype.ext (Prod.ext (G.comp_id ..) rfl)
  comp_inv a h := Subtype.ext (Prod.ext
    ((G.comp_inv ..).trans (congrArg _ a.2)) rfl)
  inv_comp a h := Subtype.ext (Prod.ext
    ((G.inv_comp ..).trans (congrArg _ (P.app_act ..).symm)) rfl)
  assoc _ _ _ _ _ := Subtype.ext (Prod.ext (G.assoc ..) rfl)

/-- Structure map of the action groupoid. -/
def map : Map P.gd G f where
  arr := pb.fst ..
  src a := a.2
  tgt _ := (P.app_act ..).symm
  comp _ _ _ := rfl


def trivial (G : GD X) : G.Action (𝟙 X) where
  act a _ _ := G.tgt.app a
  app_act _ _ _ := rfl
  act_map _ _ _ _ := by simp
  act_id _ _ h := by simpa using h
  act_comp _ _ _ _ _ := by simp

variable {X' Y' : Space k} {G' : GD X'} {f' : Y' ⟶ X'} {u : X ⟶ X'}

/-- Equivariance over a change of acting groupoid. -/
structure Equivariant (P : G.Action f) (Q : G'.Action f')
    (F : Map G G' u) (v : Y ⟶ Y') : Prop where
  over {A : _} (y : Y A) : f'.app (v.app y) = u.app (f.app y)
  act {A : _} (a : G.arr A) (y : Y A) (h) :
    v.app (P.act a y h) = Q.act (F.arr.app a) (v.app y) (by simp [over, h])

lemma equivariant_id : P.Equivariant P (refl G) (𝟙 Y) := ⟨fun _ => rfl, fun _ _ _ => rfl⟩

namespace Equivariant

variable {P} {Q : G'.Action f'} {F : Map G G' u} {v : Y ⟶ Y'} (h : P.Equivariant Q F v)

set_option backward.isDefEq.respectTransparency.types false in
def map : Map P.gd Q.gd v where
  arr := pb.lift (pb.fst .. ≫ F.arr) (pb.snd .. ≫ v)
    (by ext A a; simp [h.over, a.2])
  src _ := rfl
  tgt _ := (h.act ..).symm
  comp _ _ _ := Subtype.ext (Prod.ext (F.comp ..) rfl)


include h in
lemma trans {X'' Y'' : Space k} {G'' : GD X''} {f'' : Y'' ⟶ X''} {R : G''.Action f''}
    {u' : X' ⟶ X''} {F' : Map G' G'' u'} {v' : Y' ⟶ Y''}
    (h' : Q.Equivariant R F' v') :
    P.Equivariant R (F.trans F') (v ≫ v') where
  over _ := by simp [h.over, h'.over]
  act a y ha := by
    exact (congrArg _ (h.act a y ha)).trans (h'.act ..)

end Equivariant
end Action
end OAI.NumberTheory.Langlands.AG.GD
