module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Scene
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.SitesView

/-!
Spanning two unary presentations in a common ambient category.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient

open CategoryTheory
open Sites

variable {k l : Type} [Field k] [Field l]
variable {C : Type 2} [Category.{1} C]
variable {D U : Display k} {E V : Display l}
variable {S : Scene D C} {T : Scene E C}
variable {e : Retag k l}

variable (σ : S.aff ≅ e.functor ⋙ T.aff)
variable (i : DisplayMap U D) (j : DisplayMap V E)

/-- The matches of a span must respect affine coordinates. -/
def Tuned {P : Aff k} (x : U.Obj P) (y : V.Obj (e.obj P))
    (v : S.obj (i.obj ⟨_,x⟩) ≅ T.obj (j.obj ⟨_,y⟩)) : Prop :=
  v.hom ≫ T.port _ = S.port _ ≫ σ.hom.app P

/-- Common presentation, identifying the unary quotients by matching realized
tests over affine coordinates. -/
structure Unison where
  W : Display k
  [prest : IsPrest W]
  L : View (.refl k) W U
  R : View e W V
  [left : IsDenseView L]
  [right : IsDenseView R]
  twin (X) : S.obj (i.obj (L.obj X)) ≅ T.obj (j.obj (R.obj X))
  base (X) : Tuned σ i j (L.data X) (R.data X) (twin X)
  natural {X Y} (f : X ⟶ Y) :
    S.map (i.map (L.map f)) ≫ (twin Y).hom = (twin X).hom ≫ T.map (j.map (R.map f))

namespace Unison

attribute [instance] prest left right

variable {σ i j}

/-- All tuned pairs over one affine. -/
structure Pair (σ : S.aff ≅ e.functor ⋙ T.aff)
    (i : DisplayMap U D) (j : DisplayMap V E) (P : Aff k) where
  x : U.Obj P
  y : V.Obj (e.obj P)
  iso : S.obj (i.obj ⟨_, x⟩) ≅ T.obj (j.obj ⟨_, y⟩)
  base : Tuned σ i j x y iso

variable (u : Unison σ i j)

def pair (P) (w : u.W.Obj P) : Pair σ i j P :=
  ⟨_, _, u.twin ⟨_, w⟩, u.base _⟩

/-- The span presents exactly all matches. -/
structure Exact : Prop where
  objects (P) : Function.Bijective (u.pair P)
  arrows {X Y} (f : u.L.obj X ⟶ u.L.obj Y) (g : u.R.obj X ⟶ u.R.obj Y) :
    S.map (i.map f) ≫ (u.twin Y).hom = (u.twin X).hom ≫ T.map (j.map g) →
    ∃! h : X ⟶ Y, u.L.map h = f ∧ u.R.map h = g

end Unison
end OAI.NumberTheory.Langlands.FundamentalCurve.Ambient
