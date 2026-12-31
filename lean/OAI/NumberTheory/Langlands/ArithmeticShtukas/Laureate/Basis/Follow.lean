module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Trial

/-!
# Following a basis
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open CategoryTheory DG

attribute [local irreducible] DGCat.instCategoryObj
set_option backward.isDefEq.lazyProjDelta false

open LatticeModifications DG.Brand
variable {A B : DGCat.{0}} [Stable A] [Stable B]
variable {G : Graph} {J : Type} {m : Seal.Mode} {p : J → Price A.triCat}
  {q : J → Price B.triCat}
  {v : G.Rep A.Obj} {w : G.Rep B.Obj}
variable {D : Enh A B} {t : G.Obj → Brand B.Obj}

lemma Basis.follow (b : Basis m p v) (c : Rich m q)
    {F F' H H' : Enh A B} {α : F ⟶ F'} {β : H ⟶ H'} {k l : ℝ} {u s}
    (h : Speed p q k H) (h' : Speed p q l H') (left : Fits u F H) (right : Fits s F' H')
    (onEdge : ∀ i, Across (vertex (v.obj i) u) (vertex (v.obj i) s)
      (atV α (v.obj i)) (atV β (v.obj i))) :
    Across u s α β := by
  obtain ⟨γ,w⟩ := left.reach right α
  have e := b.ext c h h' fun i => (w.vertex _).unique (onEdge i)
  rwa [← e]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
