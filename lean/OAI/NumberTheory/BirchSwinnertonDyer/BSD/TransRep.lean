module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pointed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Obj.Vector
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RepBy.FrameRepVec

/-!
# Representatives across transactions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.CategoryTheory CategoryTheory Limits Filter P2 SharedCat

universe h

variable {I : Type*} [Finite I] [LinearOrder I]
  {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {J : Type*} [Finite J] [LinearOrder J]
  {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {K : Type*} [Finite K] [LinearOrder K]
  {V : Type*} [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {I' : Type*} [Finite I'] [LinearOrder I']
  {T' : Type*} [AddCommGroup T'] [Preorder T'] [IsOrderedAddMonoid T']
variable {J' : Type*} [Finite J'] [LinearOrder J']
  {U' : Type*} [AddCommGroup U'] [Preorder U'] [IsOrderedAddMonoid U']
variable {K' : Type*} [Finite K'] [LinearOrder K']
  {V' : Type*} [AddCommGroup V'] [Preorder V'] [IsOrderedAddMonoid V']

variable {τ : TMap₂ T U V} {σ : TMap₂ T' U' V'}
variable {α : TMap T T'} {β : TMap U U'} {γ : TMap V V'}
variable {x : T} {y : U} {z : V} {x' : T'} {y' : U'} {z' : V'}
variable {P Q R : Type*} [Category.{h} P] [Preadditive P]
  [Category.{h} Q] [Preadditive Q]
  [Category.{h} R] [Preadditive R]
variable {P' Q' R' : Type*} [Category.{h} P'] [Preadditive P']
  [Category.{h} Q'] [Preadditive Q']
  [Category.{h} R'] [Preadditive R']

variable {μ : BiAdd P Q R} {ν : BiAdd P' Q' R'}
variable {i : P ⥤ P'} {j : Q ⥤ Q'} {k : R ⥤ R'} [i.Additive] [j.Additive] [k.Additive]
variable {sq : μ.Compare ν i j k}
variable {X : Sh I T (Obj P)}
variable {Y : Sh J U (Obj Q)}
variable {Z : Sh K V (Obj R)}
variable {X' : Sh I' T' (Obj P')}
variable {Y' : Sh J' U' (Obj Q')}
variable {Z' : Sh K' V' (Obj R')}

variable {S : Stack μ.day τ X Y Z} {S' : Stack ν.day σ X' Y' Z'}
variable {p : Txn (Obj.change i) α X X'} {q : Txn (Obj.change j) β Y Y'}
  {w : Txn (Obj.change k) γ Z Z'}

namespace SharedCat.BiAdd.Compare

variable [HasVectors P] [HasVectors Q] [HasVectors R]
  [HasVectors P'] [HasVectors Q'] [HasVectors R']
variable [Vec.Prod μ] [Vec.Prod ν] [Vec.Push i] [Vec.Push j] [Vec.Push k]

open RepBy

lemma Pointed.day (h : sq.Pointed) : sq.day.Pointed :=
  ((((RelVec.one P).push i).prod ν ((RelVec.one Q).push j)).ap
      (rel_compare _ _ sq)).eq
    (((RelVec.one P).prod μ (RelVec.one Q)).push k) h

end SharedCat.BiAdd.Compare

namespace Vec

variable [HasVectors P] [HasVectors Q] [HasVectors P'] [HasVectors Q']
  {F : P ⥤ Q} {G : P' ⥤ Q'} [F.Additive] [G.Additive]
  [Vec.Push F] [Vec.Push G] [Vec.Push i] [Vec.Push j]

open RepBy

lemma PointedSq.changeSq {e : i ⋙ G ≅ F ⋙ j} (h : PointedSq e) :
    PointedSq (Obj.changeSq e) :=
  ((((RelVec.one P).push i).push G).ap (rel_changeSq _ e)).eq
    (((RelVec.one P).push F).push j) h

end Vec

namespace P2

variable {a : P} {b : Q} {c : R} {a' : P'} {b' : Q'} {c' : R'}
variable (r : RepAt X x a) (s : RepAt Y y b) (t : RepAt Z z c)
  (r' : RepAt X' x' a') (s' : RepAt Y' y' b') (t' : RepAt Z' z' c')

namespace Txn

variable (p)

/-- Transaction into larger twist, on representatives. -/
def repMap (e : α x ≤ x') : i.obj a ⟶ a' := (r.change i).send r' (p.into e)

lemma rel_repMap (e : α x ≤ x') :
    (r.change i).Rel r' (p.into e) (p.repMap r r' e) := RepBy.rel_send ..

@[simp] lemma repMap_self (r' : RepAt X' (α x) a') :
    p.repMap r r' le_rfl = (p.repIso r r').hom := by
  rw [repMap, into_self]; rfl

lemma iso_repMap (e : α x = x') : IsIso (p.repMap r r' e.le) := by
  cases e; rw [repMap_self]; infer_instance

end Txn

namespace Stack

section
variable (S)

/-- Stack into larger twist, on representatives. -/
def repMap (e : τ x y ≤ z) : μ.obj a b ⟶ c := (r.day s μ).send t (S.into e)

lemma rel_repMap (e : τ x y ≤ z) :
    (r.day s μ).Rel t (S.into e) (S.repMap r s t e) := RepBy.rel_send ..

@[simp] lemma repMap_self (t : RepAt Z (τ x y) c) :
    S.repMap r s t le_rfl = (S.repIso r s t).hom := by
  rw [repMap, into_self]; rfl

lemma iso_repMap (e : τ x y = z) : IsIso (S.repMap r s t e.le) := by
  cases e; rw [repMap_self]; infer_instance
end

@[reassoc]
lemma TransAt.repMap
    (h : S.TransAt S' p q w sq.day x y)
    (hx : α x ≤ x') (hy : β y ≤ y') (hz : γ z ≤ z')
    (e : τ x y ≤ z) (e' : σ x' y' ≤ z') :
    ν.map (p.repMap r r' hx) (q.repMap s s' hy) ≫ S'.repMap r' s' t' e' =
      (sq.app _ _).hom ≫ k.map (S.repMap r s t e) ≫ w.repMap t t' hz := by
  have l := ((p.rel_repMap r r' hx).day ν (q.rel_repMap s s' hy)).comp
    (S'.rel_repMap r' s' t' e')
  rw [h.into hx hy hz e e'] at l
  exact l.unique ((r.rel_compare s sq).comp
    (((S.rel_repMap r s t e).change k).comp (w.rel_repMap t t' hz)))

end Stack
end P2
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
