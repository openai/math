module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Descends

/-!
# Comparisons at a specified target twist

`land`, by transport; reduces to `app` in the reflexive case.
(See also `Txn.appTo` using composition.)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open CategoryTheory Limits SharedCat

variable {I J K : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable [Finite K] [LinearOrder K]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {V : Type*} [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
variable [Abelian C] [Abelian D] [Abelian E]
variable {X X' : Sh I T C} {Y Y' : Sh J U D} {Z Z' : Sh K V E}
variable {x x' : T} {y y' : U} {z z' : V}

namespace Txn

variable {F : C ⥤ D} {τ σ : TMap T U} (S : Txn F τ X Y)

/-- At a specified target twist. -/
def land (x : T) (y : U) (e : τ x = y) : F.obj ((Γ X).obj x) ≅ (Γ Y).obj y :=
  e ▸ S.app x

@[simp]
lemma land_rfl (x : T) : S.land x _ rfl = S.app x := rfl

lemma pt_land [HasVectors C] [HasVectors D] [Vec.Push F] (e : τ x = y) (v) :
    S.pt ⟨x,v⟩ = ⟨y,(Vec.push F v).ap (S.land _ _ e).hom⟩ := by subst y; rfl

include S in
lemma conc_land (e : τ x = y) (h : Concentrated X x) : Concentrated Y y := by
  subst y; exact S.conc h

@[reassoc]
lemma naturality_land (e : τ x = y) (e' : τ x' = y') (h : x ≤ x') (k : y ≤ y') :
    F.map ((Γ X).map (homOfLE h)) ≫ (S.land _ _ e').hom =
      (S.land _ _ e).hom ≫ (Γ Y).map (homOfLE k) := by
  subst y y'; exact S.naturality h

lemma hom_land (e : τ x = y) :
    (S.land _ _ e).hom = (S.app x).hom ≫ (Γ Y).map (homOfLE e.le) := by
  subst y; simp

variable {S}

@[reassoc]
lemma NatRel.land {R : Txn F τ X' Y'} {f : X ⟶ X'} {g : Y ⟶ Y'}
    (h : S.NatRel R f g) (e : τ x = y) :
    F.map ((Γmap f).app x) ≫ (R.land _ _ e).hom =
      (S.land _ _ e).hom ≫ (Γmap g).app y := by subst y; exact h x

@[reassoc]
lemma Rel.land {R : Txn F σ X' Y'} {u v} {f : Sat X X' u} {g : Sat Y Y' v}
    (h : S.Rel R f g) (e : τ x = y) (e' : σ x' = y') (i : x + u ≤ x') (j : y + v ≤ y') :
    F.map (f.Γ.app _ _ i) ≫ (R.land _ _ e').hom =
      (S.land _ _ e).hom ≫ g.Γ.app _ _ j := by subst y y'; exact h.comm ..

end Txn

namespace Stack

variable {μ : BiAdd C D E} {τ : TMap₂ T U V} (S : Stack μ τ X Y Z)

/-- At a specified target twist. -/
def land (x : T) (y : U) (z : V) (e : τ x y = z) :
    μ.obj ((Γ X).obj x) ((Γ Y).obj y) ≅ (Γ Z).obj z :=
  e ▸ S.app x y

@[simp]
lemma land_rfl (x : T) (y : U) : S.land x y _ rfl = S.app x y := rfl

lemma pt_land [HasVectors C] [HasVectors D] [HasVectors E] [Vec.Prod μ]
    (e : τ x y = z) (v w) :
    S.pt ⟨x,v⟩ ⟨y,w⟩ = ⟨z,(Vec.prod μ v w).ap (S.land _ _ _ e).hom⟩ := by subst z; rfl

include S in
lemma conc_land (e : τ x y = z) (hx : Concentrated X x) (hy : Concentrated Y y) :
    Concentrated Z z := by subst z; exact S.conc hx hy

@[reassoc]
lemma naturality_land (e : τ x y = z) (e' : τ x' y' = z')
    (h : x ≤ x') (k : y ≤ y') (l : z ≤ z') :
    μ.map ((Γ X).map (homOfLE h)) ((Γ Y).map (homOfLE k)) ≫ (S.land _ _ _ e').hom =
      (S.land _ _ _ e).hom ≫ (Γ Z).map (homOfLE l) := by
  subst z z'; exact S.naturality h k

lemma hom_land (e : τ x y = z) :
    (S.land _ _ _ e).hom = (S.app x y).hom ≫ (Γ Z).map (homOfLE e.le) := by
  subst z; simp

lemma land_left (hx : Concentrated X x) (e : τ x y = z) :
    (S.left hx).land _ _ e = S.land _ _ _ e := rfl

lemma land_right (hy : Concentrated Y y) (e : τ x y = z) :
    (S.right hy).land _ _ e = S.land _ _ _ e := rfl

variable {S}

@[reassoc]
lemma NatRel.land {R : Stack μ τ X' Y' Z'} {f : X ⟶ X'} {g : Y ⟶ Y'} {i : Z ⟶ Z'}
    (h : S.NatRel R f g i) (e : τ x y = z) :
    μ.map ((Γmap f).app x) ((Γmap g).app y) ≫ (R.land _ _ _ e).hom =
      (S.land _ _ _ e).hom ≫ (Γmap i).app z := by subst z; exact h x y

end Stack
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
