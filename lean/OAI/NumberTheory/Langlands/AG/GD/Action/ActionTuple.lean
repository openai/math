module

public import OAI.NumberTheory.Langlands.AG.GD.Product
public import OAI.NumberTheory.Langlands.AG.GD.Action

/-! # Product actions -/

@[expose] public section

open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.GD.Action
open Space

variable {k : Type} [CommRing k]

section
variable {ι : Type} {X Y Z W : ι → Space k} {G : ∀ i, GD (X i)} {H : ∀ i, GD (Y i)}
    {f : ∀ i, Z i ⟶ X i} {g : ∀ i, W i ⟶ Y i}
    (P : ∀ i, (G i).Action (f i)) (Q : ∀ i, (H i).Action (g i))

def listTuple : (tuple G).Action (pi.map f) where
  act a y e i := (P i).act (a i) (y i) (congrFun e i)
  app_act _ _ _ := funext fun i => (P i).app_act ..
  act_map _ _ _ e := funext fun i => (P i).act_map _ _ _ (congrFun e i)
  act_id _ _ _ := funext fun i => (P i).act_id ..
  act_comp _ _ _ _ _ := funext fun i => (P i).act_comp ..

lemma equivariant_tupleProj (i : ι) :
    (listTuple P).Equivariant (P i) (tupleProj G i) (pi.π Z i) :=
  ⟨fun _ => rfl, fun _ _ _ => rfl⟩

variable {P Q}

lemma equivariant_tupleMap
    {u : ∀ i, X i ⟶ Y i} {F : ∀ i, (G i).Map (H i) (u i)} {v : ∀ i, Z i ⟶ W i}
    (h : ∀ i, (P i).Equivariant (Q i) (F i) (v i)) :
    (listTuple P).Equivariant (listTuple Q) (tupleMap F) (pi.map v) where
  over _ := funext fun i => (h i).over _
  act _ _ _ := funext fun i => (h i).act ..

end

variable {X Y Z W : Space k} {G : GD X} {H : GD Y} {f : Z ⟶ X} {g : W ⟶ Y}
    (P : G.Action f) {Q : H.Action g}

/-- Adjoin a trivial parameter. -/
def rightConst (T : Space k) : G.Action ((prod.fst : Z ×ₛ T ⟶ Z) ≫ f) where
  act a y e := (P.act a y.1 e, y.2)
  app_act _ _ _ := P.app_act ..
  act_map _ _ _ e := Prod.ext (P.act_map _ _ _ e) rfl
  act_id _ _ _ := Prod.ext (P.act_id ..) rfl
  act_comp _ _ _ _ _ := Prod.ext (P.act_comp ..) rfl

lemma equivariant_rightConst (T : Space k) :
    (P.rightConst T).Equivariant P (refl G) prod.fst :=
  ⟨fun _ => rfl, fun _ _ _ => rfl⟩

variable {P}

lemma Equivariant.rightConst {u : X ⟶ Y} {F : G.Map H u} {v : Z ⟶ W}
    (h : P.Equivariant Q F v) {T T' : Space k} (t : T ⟶ T') :
    (P.rightConst T).Equivariant (Q.rightConst T') F
      (prod.lift (prod.fst ≫ v) (prod.snd ≫ t)) where
  over _ := h.over _
  act _ _ _ := Prod.ext (h.act ..) rfl

end OAI.NumberTheory.Langlands.AG.GD.Action
