module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Trans
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pt

/-!
# Vector compatibility at twists
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open CategoryTheory Limits Filter SharedCat

namespace SharedCat.BiAdd.Compare

variable {P Q R : Type*} [Category* P] [Preadditive P]
  [Category* Q] [Preadditive Q]
  [Category* R] [Preadditive R]
variable {P' Q' R' : Type*} [Category* P'] [Preadditive P']
  [Category* Q'] [Preadditive Q']
  [Category* R'] [Preadditive R']

variable {μ : BiAdd P Q R} {ν : BiAdd P' Q' R'}
variable {i : P ⥤ P'} {j : Q ⥤ Q'} {k : R ⥤ R'}
variable {sq : μ.Compare ν i j k}

variable [HasVectors P] [HasVectors Q] [HasVectors R]
  [HasVectors P'] [HasVectors Q'] [HasVectors R']
variable [Vec.Prod μ] [Vec.Prod ν] [Vec.Push i] [Vec.Push j] [Vec.Push k]

/-- Comparison respects products of unit vectors. -/
def Pointed (sq : μ.Compare ν i j k) : Prop :=
  (Vec.prod ν (Vec.push i Vec.one) (Vec.push j Vec.one)).ap (sq.app _ _).hom =
    Vec.push k (Vec.prod μ Vec.one Vec.one)

lemma Pointed.prod (h : sq.Pointed) {X : P} {Y : Q} (u : Vec X) (v : Vec Y) :
    (Vec.prod ν (Vec.push i u) (Vec.push j v)).ap (sq.app _ _).hom =
      Vec.push k (Vec.prod μ u v) := by
  rw [show u = Vec.one.ap u.hom by simp [Vec.ap_one],
    show v = Vec.one.ap v.hom by simp [Vec.ap_one]]
  rw [← Vec.push_ap, ← Vec.push_ap, ← Vec.prod_ap, ← Vec.ap_comp, sq.naturality,
    Vec.ap_comp, h, Vec.push_ap, Vec.prod_ap]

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
variable {P Q R : Type*} [Category* P] [Abelian P]
  [Category* Q] [Abelian Q]
  [Category* R] [Abelian R]
variable {P' Q' R' : Type*} [Category* P'] [Abelian P']
  [Category* Q'] [Abelian Q']
  [Category* R'] [Abelian R']

variable {μ : BiAdd P Q R} {ν : BiAdd P' Q' R'}
variable {i : P ⥤ P'} {j : Q ⥤ Q'} {k : R ⥤ R'}
variable {sq : μ.Compare ν i j k}
variable {X : Sh I T P}
variable {Y : Sh J U Q}
variable {Z : Sh K V R}
variable {X' : Sh I' T' P'}
variable {Y' : Sh J' U' Q'}
variable {Z' : Sh K' V' R'}

variable {S : Stack μ τ X Y Z} {S' : Stack ν σ X' Y' Z'}
variable {p : Txn i α X X'} {q : Txn j β Y Y'}
  {w : Txn k γ Z Z'}
variable [HasVectors P] [HasVectors Q] [HasVectors R]
  [HasVectors P'] [HasVectors Q'] [HasVectors R']
variable [Vec.Prod μ] [Vec.Prod ν] [Vec.Push i] [Vec.Push j] [Vec.Push k]

lemma transAt_pt [VectorSpan P] [VectorSpan Q]
    [VectorSpan P'] [VectorSpan Q'] [VectorSpan R']
    [Vec.SpanPush i] [Vec.SpanPush j] [Vec.SpanProd ν]
    (hp : sq.Pointed)
    (hx : Vec.Spanned ((Γ X).obj x)) (hy : Vec.Spanned ((Γ Y).obj y))
    (h : ∀ u v, w.pt (S.pt ⟨x,u⟩ ⟨y,v⟩) ≤ S'.pt (p.pt ⟨x,u⟩) (q.pt ⟨y,v⟩)) :
    S.TransAt S' p q w sq x y := by
  refine ⟨Pt.deg_mono (h 0 0), ?_⟩
  have b := (hx.push i).prod (hy.push j) ν
  have c := (((hx.push i).iso (p.app x)).prod ((hy.push j).iso (q.app y)) ν).iso (S'.app _ _)
  apply b.ext c.spanned
  rintro _ ⟨_, ⟨u,-,rfl⟩, _, ⟨v,-,rfl⟩,rfl⟩
  rw [Vec.ap_comp, Vec.prod_ap, Vec.ap_comp, hp.prod,
    Vec.ap_comp, Vec.push_ap, Txn.into, Vec.ap_comp]
  exact (h u v).choose_spec.symm

end P2.Stack
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
