module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Trans
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.AssocSquare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FlatCube

/-!
# Compatibility survives rebasing
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open CategoryTheory Limits Filter SharedCat SharedCat.Tracks

variable {P Q R : Type*} [Category* P] [Abelian P]
  [Category* Q] [Abelian Q]
  [Category* R] [Abelian R]
variable {P' Q' R' : Type*} [Category* P'] [Abelian P']
  [Category* Q'] [Abelian Q']
  [Category* R'] [Abelian R']

variable {μ : BiAdd P Q R} {ν : BiAdd P' Q' R'}
variable {i : P ⥤ P'} {j : Q ⥤ Q'} {k : R ⥤ R'}
variable {sq : μ.Compare ν i j k}

variable {P₂ Q₂ R₂ : Type*} [Category* P₂] [Abelian P₂]
  [Category* Q₂] [Abelian Q₂]
  [Category* R₂] [Abelian R₂]
variable {P₂' Q₂' R₂' : Type*} [Category* P₂'] [Abelian P₂']
  [Category* Q₂'] [Abelian Q₂']
  [Category* R₂'] [Abelian R₂']

variable {μ₂ : BiAdd P₂ Q₂ R₂} {ν₂ : BiAdd P₂' Q₂' R₂'}
variable {i₂ : P₂ ⥤ P₂'} {j₂ : Q₂ ⥤ Q₂'} {k₂ : R₂ ⥤ R₂'}
variable {sq₂ : μ₂.Compare ν₂ i₂ j₂ k₂}

variable {F : P ⥤ P₂}
variable {G : Q ⥤ Q₂}
variable {H : R ⥤ R₂}
variable {F' : P' ⥤ P₂'}
variable {G' : Q' ⥤ Q₂'}
variable {H' : R' ⥤ R₂'}
variable {a : μ.Compare μ₂ F G H}
variable {b : ν.Compare ν₂ F' G' H'}
variable {ei : F ⋙ i₂ ≅ i ⋙ F'}
variable {ej : G ⋙ j₂ ≅ j ⋙ G'}
variable {ek : H ⋙ k₂ ≅ k ⋙ H'}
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
variable {X : Sh I T P}
variable {Y : Sh J U Q}
variable {Z : Sh K V R}
variable {X' : Sh I' T' P'}
variable {Y' : Sh J' U' Q'}
variable {Z' : Sh K' V' R'}

variable {S : Stack μ τ X Y Z} {S' : Stack ν σ X' Y' Z'}
variable {p : Txn i α X X'} {q : Txn j β Y Y'}
  {w : Txn k γ Z Z'}
variable {X₂ : Sh I T P₂}
variable {Y₂ : Sh J U Q₂}
variable {Z₂ : Sh K V R₂}
variable {X₂' : Sh I' T' P₂'}
variable {Y₂' : Sh J' U' Q₂'}
variable {Z₂' : Sh K' V' R₂'}

variable {S₂ : Stack μ₂ τ X₂ Y₂ Z₂} {S₂' : Stack ν₂ σ X₂' Y₂' Z₂'}
variable {p₂ : Txn i₂ α X₂ X₂'} {q₂ : Txn j₂ β Y₂ Y₂'}
  {w₂ : Txn k₂ γ Z₂ Z₂'}
variable {ox : Txn F (TMap.id T) X X₂}
variable {oy : Txn G (TMap.id U) Y Y₂}
variable {oz : Txn H (TMap.id V) Z Z₂}
variable {ox' : Txn F' (TMap.id T') X' X₂'}
variable {oy' : Txn G' (TMap.id U') Y' Y₂'}
variable {oz' : Txn H' (TMap.id V') Z' Z₂'}

namespace Txn

set_option backward.isDefEq.respectTransparency false in
lemma Square.tracks (h : p.Square p₂ ox ox' ei) (x : T) :
    Tracks (over ei (ox.app x).symm) (ox'.app (α x)).symm
      (p.app x).hom (p₂.app x).hom := by
  simp only [Tracks, over, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  erw [← cancel_epi (i₂.map (ox.app x).hom), h.comm_assoc, Iso.hom_inv_id,
    Category.comp_id, Category.assoc, ← i₂.map_comp_assoc, Iso.hom_inv_id,
    i₂.map_id, Category.id_comp]
  rfl

lemma Square.tracks_into (h : p.Square p₂ ox ox' ei) (hx : α x ≤ x') :
    Tracks (over ei (ox.app x).symm) (ox'.app x').symm
      (p.into hx) (p₂.into hx) :=
  (h.tracks x).comp (show Tracks (ox'.app (α x)).symm (ox'.app x').symm
    ((Γ X').map (homOfLE hx)) ((Γ X₂').map (homOfLE hx)) from ox'.inv_naturality hx)

end Txn

namespace Stack

lemma TransAt.rebase (h : S.TransAt S' p q w sq x y)
    (hS : S.Square S₂ ox oy oz a) (hS' : S'.Square S₂' ox' oy' oz' b)
    (hp : p.Square p₂ ox ox' ei) (hq : q.Square q₂ oy oy' ej)
    (hw : w.Square w₂ oz oz' ek)
    (cube : sq.FlatAt sq₂ a b ei ej ek ((Γ X).obj x) ((Γ Y).obj y)) :
    S₂.TransAt S₂' p₂ q₂ w₂ sq₂ x y :=
  ⟨h.twist, Tracks.eq
    ((b.tracks (hp.tracks x) (hq.tracks y)).comp (hS'.tracks (α x) (β y)))
    ((cube.tracks _ _).comp
      (((hS.tracks x y).along ek).comp (hw.tracks_into h.twist)))
    h.comm⟩

end Stack

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
