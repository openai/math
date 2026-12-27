module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ray


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open CategoryTheory Limits Filter BSD.SharedCat

variable {I J K : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable [Finite K] [LinearOrder K]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {V : Type*} [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
variable [Abelian C] [Abelian D] [Abelian E]

structure Txn (F : C ⥤ D) (τ : TMap T U) (X : Sh I T C) (Y : Sh J U D) where
  app (x : T) : F.obj ((Γ X).obj x) ≅ (Γ Y).obj (τ x)
  naturality {x y : T} (h : x ≤ y) :
    F.map ((Γ X).map (homOfLE h)) ≫ (app y).hom =
      (app x).hom ≫ (Γ Y).map (homOfLE (τ.monotone h))
  conc {x : T} : Concentrated X x → Concentrated Y (τ x)

namespace Txn

variable {F F' : C ⥤ D} {G : D ⥤ E} {τ τ' : TMap T U} {σ : TMap U V}
variable {X : Sh I T C} {Y : Sh J U D} {Z : Sh K V E}

attribute [reassoc] naturality

@[ext]
theorem ext {S S' : Txn F τ X Y} (h : ∀ x, S.app x = S'.app x) : S = S' := by
  cases S; cases S'; congr; exact funext h

def iso (S : Txn F τ X Y) : Γ X ⋙ F ≅ τ.functor ⋙ Γ Y :=
  NatIso.ofComponents S.app (fun f => S.naturality f.le)

@[simp] lemma iso_app (S : Txn F τ X Y) (x : T) : S.iso.app x = S.app x := rfl

def id (X : Sh I T C) : Txn (𝟭 C) (TMap.id T) X X where
  app _ := Iso.refl _
  naturality _ := (Category.comp_id _).trans (Category.id_comp _).symm
  conc h := h

@[simp] lemma id_app (x : T) : (id X).app x = Iso.refl _ := rfl

set_option backward.isDefEq.respectTransparency false in
def trans (S : Txn F τ X Y) (R : Txn G σ Y Z) :
    Txn (F ⋙ G) (τ.trans σ) X Z where
  app x := G.mapIso (S.app x) ≪≫ R.app (τ x)
  naturality h := by
    simp only [Functor.comp_map, TMap.trans_apply, Iso.trans_hom, Functor.mapIso_hom,
      Category.assoc]
    rw [← G.map_comp_assoc, S.naturality, G.map_comp_assoc, R.naturality]
  conc h := R.conc (S.conc h)


@[simp] lemma trans_app (S : Txn F τ X Y) (R : Txn G σ Y Z) (x : T) :
    (S.trans R).app x = G.mapIso (S.app x) ≪≫ R.app (τ x) := rfl

def changeF (S : Txn F τ X Y) (i : F ≅ F') : Txn F' τ X Y where
  app x := (i.app _).symm ≪≫ S.app x
  naturality h := by simp [naturality]
  conc h := S.conc h

@[simp] lemma changeF_app (S : Txn F τ X Y) (i : F ≅ F') (x : T) :
    (S.changeF i).app x = (i.app _).symm ≪≫ S.app x := rfl

/-- Compatibility square, useful for comparing composites. -/
def Agrees (S : Txn F τ X Y) (S' : Txn F' τ' X Y) (u : F ⟶ F') (h : ∀ x, τ x ≤ τ' x) : Prop :=
  ∀ x, u.app _ ≫ (S'.app x).hom = (S.app x).hom ≫ (Γ Y).map (homOfLE (h x))

@[reassoc]
lemma inv_naturality (S : Txn F τ X Y) {x y : T} (h : x ≤ y) :
    (Γ Y).map (homOfLE (τ.monotone h)) ≫ (S.app y).inv =
      (S.app x).inv ≫ F.map ((Γ X).map (homOfLE h)) := by
  rw [← cancel_epi (S.app x).hom, ← naturality_assoc, Iso.hom_inv_id_assoc,
    Iso.hom_inv_id, Category.comp_id]

end Txn
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
