module

public import OAI.NumberTheory.Langlands.DG.Strict.DGStrict

/-!
# Axioms for a comma dg category at cohomology level

Full, essentially surjective, conservative to triples. With the
triangulated structure this is enough even for control of the
kernel on H⁰.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory

universe u v w w'

variable {C : DGCat.{u}} {D : DGCat.{v}} {E : DGCat.{w}}
    (F : Strict C E) (G : Strict D E)
    {T : DGCat.{w'}} (p : Strict T C) (q : Strict T D)
    (arr : ∀ X, F.obj (p.obj X) ⟶ G.obj (q.obj X))

structure IsComma : Prop where
  natural {X Y} (f : X ⟶ Y) :
    arr X ≫ G.h.map (q.h.map f) = F.h.map (p.h.map f) ≫ arr Y
  essSurj {x y} (e : F.obj x ⟶ G.obj y) :
    ∃ (X : T.Obj) (i : p.obj X ≅ x) (j : q.obj X ≅ y),
      arr X ≫ G.h.map j.hom = F.h.map i.hom ≫ e
  full {X Y} (a : p.obj X ⟶ p.obj Y) (b : q.obj X ⟶ q.obj Y)
    (comm : arr X ≫ G.h.map b = F.h.map a ≫ arr Y) :
    ∃ f : X ⟶ Y, p.h.map f = a ∧ q.h.map f = b
  iso {X Y} (f : X ⟶ Y) : IsIso (p.h.map f) → IsIso (q.h.map f) → IsIso f

end OAI.NumberTheory.Langlands.DG
