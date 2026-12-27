module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RepBy.RepDay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Push
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRebase

/-!
# Representatives of section spaces

Along a transaction covering an additive change of coefficients, a
representative `r` of one section space can be transported to
`r.viaTxn S` at the corresponding target section space. In particular
for coefficients pushed along F we have `r.viaPush F`. For a pair of
representatives on either side of the transaction `S`, there is a
canonical comparison `S.repIso r s`. Here we give its naturality,
rebase and composition rules. Also: slot pushes and comparison for an
exterior product (Stack).
-/

@[expose] public section
noncomputable section
set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open _root_.CategoryTheory CategoryTheory SharedCat

universe h
variable {I J K : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
  [Finite K] [LinearOrder K]
variable {T U V : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
  [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {P Q R P' Q' R' : Type*} [Category.{h} P] [Category.{h} Q] [Category.{h} R]
  [Category.{h} P'] [Category.{h} Q'] [Category.{h} R']
  [Preadditive P] [Preadditive Q] [Preadditive R]
  [Preadditive P'] [Preadditive Q'] [Preadditive R']

abbrev RepAt (X : Sh I T (Obj P)) (t : T) := RepBy ((Γ X).obj t)

variable {X X₁ : Sh I T (Obj P)} {Y Y₁ : Sh J U (Obj Q)} {Z : Sh K V (Obj R)}
variable {X' : Sh I T (Obj P')} {Y' : Sh J U (Obj Q')} {Z' : Sh K V (Obj R')}
variable {i : P ⥤ P'} {j : Q ⥤ Q'} {k : R ⥤ R'} [i.Additive] [j.Additive] [k.Additive]
variable {t t' : T} {u : U} {x x₁ : P} {y y₁ : Q} {z : R}

section

variable {F : P ⥤ Q} [F.Additive] {τ τ₁ : TMap T U}
variable (S : Txn (Obj.change F) τ X Y)
variable (S₁ : Txn (Obj.change F) τ₁ X₁ Y₁)

variable (r : RepAt X t x) (r₁ : RepAt X₁ t' x₁)

namespace RepBy

@[elab_without_expected_type]
def viaTxn : RepAt Y (τ t) (F.obj x) :=
  (r.change F).pre (S.app t).symm

lemma rel_viaTxn :
    (r.change F).Rel (r.viaTxn S) (S.app t).hom (𝟙 _) := by
  simp [Rel,viaTxn]

end RepBy

namespace Txn

variable (s : RepAt Y (τ t) y) (s₁ : RepAt Y₁ (τ₁ t') y₁)

def repIso : F.obj x ≅ y := (r.change F).sendIso s (S.app t)

lemma rel_repIso :
    (r.change F).Rel s (S.app t).hom (S.repIso r s).hom := RepBy.rel_send ..

@[simp] lemma repIso_viaTxn : S.repIso r (r.viaTxn S) = Iso.refl _ :=
  Iso.ext ((S.rel_repIso ..).unique (r.rel_viaTxn S))

lemma repIso_cmp : S.repIso r s = (r.viaTxn S).cmp s := by
  apply Iso.ext
  have h := (r.rel_viaTxn S).comp ((r.viaTxn S).rel_cmp s)
  rw [Category.comp_id,Category.id_comp] at h
  exact (S.rel_repIso ..).unique h

/-- Naturality in an arbitrary pair of representatives on either side. -/
@[reassoc]
lemma repIso_sq {f : _} {g : _}
    (h : (Obj.change F).map f ≫ (S₁.app t').hom = (S.app t).hom ≫ g) :
    F.map (r.send r₁ f) ≫ (S₁.repIso r₁ s₁).hom = (S.repIso r s).hom ≫ s.send s₁ g := by
  have hx := ((r.rel_send r₁ f).change F).comp (S₁.rel_repIso r₁ s₁)
  rw [h] at hx
  exact hx.unique ((S.rel_repIso r s).comp (s.rel_send s₁ g))

lemma viaTxn_send {f : _} {g : _}
    (h : (Obj.change F).map f ≫ (S₁.app t').hom = (S.app t).hom ≫ g) :
    (r.viaTxn S).send (r₁.viaTxn S₁) g = F.map (r.send r₁ f) := by
  simpa using (S.repIso_sq S₁ r r₁ (r.viaTxn S) (r₁.viaTxn S₁) h).symm

section
variable {G : Q ⥤ R} [G.Additive] {σ : TMap U V}
variable (T' : Txn (Obj.change G) σ Y Z)

/-- Spelling the transitive iso with change as the coefficient functor. -/
def chain : Txn (Obj.change (F ⋙ G)) (τ.trans σ) X Z :=
  (S.trans T').changeF (Obj.changeComp F G).symm

lemma repIso_chain (v : RepAt Z (σ (τ t)) z) :
    (S.chain T').repIso r v = G.mapIso (S.repIso r s) ≪≫ T'.repIso s v := by
  apply Iso.ext
  apply ((S.chain T').rel_repIso ..).unique
  have h := (r.rel_changeComp F G).comp
    (((S.rel_repIso r s).change G).comp (T'.rel_repIso s v))
  erw [Category.id_comp (G.map _ ≫ _)] at h
  exact h

lemma viaTxn_chain :
    r.viaTxn (S.chain T') = (r.viaTxn S).viaTxn T' := by
  apply RepBy.uniq_post _ _ (r.rel_viaTxn (S.chain T'))
  have h := (S.chain T').rel_repIso r ((r.viaTxn S).viaTxn T')
  rw [repIso_chain (s := r.viaTxn S), repIso_viaTxn, repIso_viaTxn,
      G.mapIso_refl, Iso.refl_trans] at h
  exact h

end

section
variable {G : P' ⥤ Q'} [G.Additive]
variable (a : Txn (Obj.change i) (TMap.id T) X X') (b : Txn (Obj.change j) (TMap.id U) Y Y')

lemma rel_rebaseApp (sq : i ⋙ G ≅ F ⋙ j) :
    ((r.viaTxn a).change G).Rel (s.viaTxn b)
      (S.rebaseApp a b (Obj.changeSq sq) t).hom
      ((sq.app x).hom ≫ j.map (S.repIso r s).hom) := by
  have ha : (r.viaTxn a).Rel (r.change i) (a.app t).inv (𝟙 _) :=
    RepBy.Rel.symm (i := Iso.refl _) (r.rel_viaTxn a)
  have hs := r.rel_changeSq sq
  have h := (ha.change G).comp (hs.comp (((S.rel_repIso r s).change j).comp (s.rel_viaTxn b)))
  rw [G.map_id,Category.id_comp,Category.comp_id] at h
  exact h

lemma repIso_rebase (sq : i ⋙ G ≅ F ⋙ j) (h : Transfers τ X' Y') :
    (S.rebase a b (Obj.changeSq sq) h).repIso (r.viaTxn a) (s.viaTxn b) =
      sq.app x ≪≫ j.mapIso (S.repIso r s) :=
  Iso.ext (((S.rebase a b (Obj.changeSq sq) h).rel_repIso ..).unique
    (S.rel_rebaseApp r s a b sq))

end
end Txn

end

namespace RepBy

variable (F : P ⥤ Q) [F.Additive]
variable (r : RepAt X t x) (r₁ : RepAt X₁ t' x₁)

abbrev viaPush :
    RepAt ((Sh.push (Obj.change F)).obj X) t (F.obj x) :=
  r.viaTxn (Txn.push _ _)

lemma viaPush_sat {d : T} (f : Sat X X₁ d) (ht : t + d ≤ t') :
    (r.viaPush F).send (r₁.viaPush F) ((f.push (Obj.change F)).Γ.app t t' ht) =
      F.map (r.send r₁ (f.Γ.app t t' ht)) :=
  Txn.viaTxn_send _ _ _ _ ((Txn.rel_push _ f).comm t t' ht)

variable {F} in
lemma viaPush_changeNat {H : P ⥤ Q} [H.Additive] (a : F ⟶ H) :
    (r.viaPush F).Rel (r.viaPush H)
      ((sections I _).map (Functor.whiskerLeft (X.obj t) (Obj.changeNat a))) (a.app x) := by
  have h := r.rel_viaTxn (Txn.push (Obj.change F) _)
  have i : (r.viaPush F).Rel (r.change F) ((Txn.push (Obj.change F) X).app t).inv (𝟙 _) :=
    Rel.symm (i := Iso.refl _) h
  have j := i.comp ((r.rel_changeNat a).comp (r.rel_viaTxn (Txn.push _ _)))
  rw [Txn.natural_push] at j
  erw [Iso.inv_hom_id_assoc ((Txn.push (Obj.change F) X).app t), Category.id_comp, Category.comp_id] at j
  exact j

end RepBy

namespace Stack

variable {μ : BiAdd P Q R} {τ : TMap₂ T U V}
variable (S : Stack μ.day τ X Y Z)
variable (r : RepAt X t x) (s : RepAt Y u y) (v : RepAt Z (τ t u) z)

def repIso : μ.obj x y ≅ z :=
  (r.day s μ).sendIso v (S.app t u)

lemma rel_repIso :
    (r.day s μ).Rel v (S.app t u).hom (S.repIso r s v).hom := RepBy.rel_send ..

/-- Stack after freezing the first representative. -/
def leftRep (hx : Concentrated X t) :
    Txn (Obj.change (μ.left x)) (τ.left t) Y Z :=
  (S.left hx).changeF (r.freezeLeft μ)

def rightRep (hy : Concentrated Y u) :
    Txn (Obj.change (μ.right y)) (τ.right u) X Z :=
  (S.right hy).changeF (s.freezeRight μ)

lemma leftRep_repIso (hx : Concentrated X t) :
    (S.leftRep r hx).repIso s v = S.repIso r s v := by
  apply Iso.ext
  apply ((S.leftRep r hx).rel_repIso s v).unique
  have e := RepBy.Rel.symm (i := Iso.refl _) (e := (r.freezeLeft μ).app _) (r.rel_freezeLeft s μ)
  have h := e.comp (S.rel_repIso r s v)
  rw [Iso.refl_inv, Category.id_comp] at h
  exact h

lemma rightRep_repIso (hy : Concentrated Y u) :
    (S.rightRep s hy).repIso r v = S.repIso r s v := by
  apply Iso.ext
  apply ((S.rightRep s hy).rel_repIso r v).unique
  have e := RepBy.Rel.symm (i := Iso.refl _) (e := (s.freezeRight μ).app _) (r.rel_freezeRight s μ)
  have h := e.comp (S.rel_repIso r s v)
  rw [Iso.refl_inv, Category.id_comp] at h
  exact h

variable {Z₁ : Sh K V (Obj R)} {τ₁ : TMap₂ T U V}
variable (S₁ : Stack μ.day τ₁ X₁ Y₁ Z₁) {u' : U} {z₁ : R}
variable (r₁ : RepAt X₁ t' x₁) (s₁ : RepAt Y₁ u' y₁)
  (v₁ : RepAt Z₁ (τ₁ t' u') z₁)

@[reassoc]
lemma repIso_sq {f : _} {g : _} {h : _}
    (e : μ.day.map f g ≫ (S₁.app t' u').hom = (S.app t u).hom ≫ h) :
    μ.map (r.send r₁ f) (s.send s₁ g) ≫ (S₁.repIso r₁ s₁ v₁).hom =
      (S.repIso r s v).hom ≫ v.send v₁ h := by
  have hx := ((r.rel_send r₁ f).day μ (s.rel_send s₁ g)).comp (S₁.rel_repIso r₁ s₁ v₁)
  rw [e] at hx
  exact hx.unique ((S.rel_repIso r s v).comp (v.rel_send v₁ h))

variable (a : Txn (Obj.change i) (TMap.id T) X X') (b : Txn (Obj.change j) (TMap.id U) Y Y')
  (c : Txn (Obj.change k) (TMap.id V) Z Z')
variable {ν : BiAdd P' Q' R'} (sq : μ.Compare ν i j k)

lemma rel_rebaseApp :
    ((r.viaTxn a).day (s.viaTxn b) ν).Rel (v.viaTxn c)
      (S.rebaseApp a b c sq.day t u).hom
      ((sq.app x y).hom ≫ k.map (S.repIso r s v).hom) := by
  have ha := RepBy.Rel.symm (i := Iso.refl _) (r.rel_viaTxn a)
  have hb := RepBy.Rel.symm (i := Iso.refl _) (s.rel_viaTxn b)
  have h := (ha.day ν hb).comp
    ((r.rel_compare s sq).comp (((S.rel_repIso r s v).change k).comp (v.rel_viaTxn c)))
  rw [Iso.refl_inv,Iso.refl_inv,BiAdd.map_id,Category.id_comp,Category.comp_id] at h
  exact h

lemma repIso_rebase (h : Transfers τ X' Y' Z') :
    (S.rebase a b c sq.day h).repIso (r.viaTxn a) (s.viaTxn b) (v.viaTxn c) =
      sq.app x y ≪≫ k.mapIso (S.repIso r s v) :=
  Iso.ext (((S.rebase a b c sq.day h).rel_repIso ..).unique
    (S.rel_rebaseApp r s v a b c sq))

end Stack

namespace RepBy

variable {μ : BiAdd P Q R} {τ : TMap₂ T U V}
variable (S : Stack μ.day τ X Y Z)
variable (r : RepAt X t x) (s : RepAt Y u y)

def viaStack : RepAt Z (τ t u) (μ.obj x y) :=
  (r.day s μ).pre (S.app t u).symm

lemma rel_viaStack :
    (r.day s μ).Rel (r.viaStack S s) (S.app t u).hom (𝟙 _) := by
  simp [Rel,viaStack]

@[simp] lemma repIso_viaStack : S.repIso r s (r.viaStack S s) = Iso.refl _ :=
  Iso.ext ((S.rel_repIso ..).unique (r.rel_viaStack S s))

end RepBy

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
