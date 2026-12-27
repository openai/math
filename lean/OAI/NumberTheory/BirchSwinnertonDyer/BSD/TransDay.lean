module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TransSquare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RepBy.RepDay

/-!
# Compatibility after Day rebasing
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.CategoryTheory CategoryTheory Limits Filter SharedCat P2

universe h

variable {P Q R : Type*} [Category.{h} P] [Preadditive P]
  [Category.{h} Q] [Preadditive Q]
  [Category.{h} R] [Preadditive R]
variable {P' Q' R' : Type*} [Category.{h} P'] [Preadditive P']
  [Category.{h} Q'] [Preadditive Q']
  [Category.{h} R'] [Preadditive R']

variable {μ : BiAdd P Q R} {ν : BiAdd P' Q' R'}
variable {i : P ⥤ P'} {j : Q ⥤ Q'} {k : R ⥤ R'} [i.Additive] [j.Additive] [k.Additive]
variable {sq : μ.Compare ν i j k}

variable {P₂ Q₂ R₂ : Type*} [Category.{h} P₂] [Preadditive P₂]
  [Category.{h} Q₂] [Preadditive Q₂]
  [Category.{h} R₂] [Preadditive R₂]
variable {P₂' Q₂' R₂' : Type*} [Category.{h} P₂'] [Preadditive P₂']
  [Category.{h} Q₂'] [Preadditive Q₂']
  [Category.{h} R₂'] [Preadditive R₂']

variable {μ₂ : BiAdd P₂ Q₂ R₂} {ν₂ : BiAdd P₂' Q₂' R₂'}
variable {i₂ : P₂ ⥤ P₂'} {j₂ : Q₂ ⥤ Q₂'} {k₂ : R₂ ⥤ R₂'} [i₂.Additive] [j₂.Additive] [k₂.Additive]
variable {sq₂ : μ₂.Compare ν₂ i₂ j₂ k₂}

variable {F : P ⥤ P₂} [F.Additive]
variable {G : Q ⥤ Q₂} [G.Additive]
variable {H : R ⥤ R₂} [H.Additive]
variable {F' : P' ⥤ P₂'} [F'.Additive]
variable {G' : Q' ⥤ Q₂'} [G'.Additive]
variable {H' : R' ⥤ R₂'} [H'.Additive]
variable {a : μ.Compare μ₂ F G H}
variable {b : ν.Compare ν₂ F' G' H'}
variable {ei : F ⋙ i₂ ≅ i ⋙ F'}
variable {ej : G ⋙ j₂ ≅ j ⋙ G'}
variable {ek : H ⋙ k₂ ≅ k ⋙ H'}

namespace SharedCat.BiAdd.Compare

set_option backward.isDefEq.respectTransparency false in
lemma Flat.day_at (cube : sq.Flat sq₂ a b ei ej ek)
    {X : Obj P} {Y : Obj Q} (hx : (reps P).essImage X) (hy : (reps Q).essImage Y) :
    sq.day.FlatAt sq₂.day a.day b.day
      (Obj.changeSq ei) (Obj.changeSq ej) (Obj.changeSq ek) X Y := by
  obtain ⟨x,⟨hx⟩⟩ := hx
  obtain ⟨y,⟨hy⟩⟩ := hy
  let r : RepBy X x := ⟨hx.symm⟩
  let s : RepBy Y y := ⟨hy.symm⟩
  apply (((r.change F).rel_compare (s.change G) sq₂).comp
    (((r.rel_compare s a).change k₂).comp ((r.day s μ).rel_changeSq ek))).inject
  erw [cube x y]
  exact ((r.rel_changeSq ei).day ν₂ (s.rel_changeSq ej)).comp
    (((r.change i).rel_compare (s.change j) b).comp ((r.rel_compare s sq).change H'))

end SharedCat.BiAdd.Compare

namespace P2.Stack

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
variable {X : Sh I T (Obj P)}
variable {Y : Sh J U (Obj Q)}
variable {Z : Sh K V (Obj R)}
variable {X' : Sh I' T' (Obj P')}
variable {Y' : Sh J' U' (Obj Q')}
variable {Z' : Sh K' V' (Obj R')}

variable {S : Stack μ.day τ X Y Z} {S' : Stack ν.day σ X' Y' Z'}
variable {p : Txn (Obj.change i) α X X'} {q : Txn (Obj.change j) β Y Y'}
  {w : Txn (Obj.change k) γ Z Z'}
variable {X₂ : Sh I T (Obj P₂)}
variable {Y₂ : Sh J U (Obj Q₂)}
variable {Z₂ : Sh K V (Obj R₂)}
variable {X₂' : Sh I' T' (Obj P₂')}
variable {Y₂' : Sh J' U' (Obj Q₂')}
variable {Z₂' : Sh K' V' (Obj R₂')}

variable {S₂ : Stack μ₂.day τ X₂ Y₂ Z₂} {S₂' : Stack ν₂.day σ X₂' Y₂' Z₂'}
variable {p₂ : Txn (Obj.change i₂) α X₂ X₂'} {q₂ : Txn (Obj.change j₂) β Y₂ Y₂'}
  {w₂ : Txn (Obj.change k₂) γ Z₂ Z₂'}
variable {ox : Txn (Obj.change F) (TMap.id T) X X₂}
variable {oy : Txn (Obj.change G) (TMap.id U) Y Y₂}
variable {oz : Txn (Obj.change H) (TMap.id V) Z Z₂}
variable {ox' : Txn (Obj.change F') (TMap.id T') X' X₂'}
variable {oy' : Txn (Obj.change G') (TMap.id U') Y' Y₂'}
variable {oz' : Txn (Obj.change H') (TMap.id V') Z' Z₂'}

lemma TransAt.rebase_day (h : S.TransAt S' p q w sq.day x y)
    (hS : S.Square S₂ ox oy oz a.day) (hS' : S'.Square S₂' ox' oy' oz' b.day)
    (hp : p.Square p₂ ox ox' (Obj.changeSq ei)) (hq : q.Square q₂ oy oy' (Obj.changeSq ej))
    (hw : w.Square w₂ oz oz' (Obj.changeSq ek))
    (cube : sq.Flat sq₂ a b ei ej ek)
    (hx : (reps P).essImage ((Γ X).obj x))
    (hy : (reps Q).essImage ((Γ Y).obj y)) :
    S₂.TransAt S₂' p₂ q₂ w₂ sq₂.day x y :=
  h.rebase hS hS' hp hq hw (cube.day_at hx hy)

end P2.Stack
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
