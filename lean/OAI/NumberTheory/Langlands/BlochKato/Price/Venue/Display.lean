module

public import OAI.NumberTheory.Langlands.BlochKato.Price.VenueBasic
public import OAI.NumberTheory.Langlands.BlochKato.Price.Venue.Glue

/-!
# Wire presentations

In constructing the stabilization of `C`, once we have a matrix
algebra `D` and tensor on it, we abstract away from matrices and
use *wires* representing objects of `C`. This file specifies the
wire interface (`Display`).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.Venue

open scoped Ac

variable {O : Type} [CommRing O]

/-- A family of wires representing objects; the algebra arrows
between any two of them exactly correspond to the morphisms in C;
and a tensor of wires representing tensor. -/
structure Display (C : Venue O) (D : Draft O) where
  Wire : C → Type
  draw {X Y : C} : Wire X → Wire Y → Mor X Y → D.R
  add {X Y} (i : Wire X) (j : Wire Y) (f g : Mor X Y) :
    draw i j (f+g) = draw i j f + draw i j g
  scale {X Y} (i : Wire X) (j : Wire Y) (a) (f : Mor X Y) :
    draw i j (C.scale a f) = a • draw i j f
  mul {X Y Z} (i : Wire X) (j : Wire Y) (k : Wire Z)
    (f : Mor X Y) (g : Mor Y Z) :
    draw j k g * draw i j f = draw i k (f ≫ₐ g)
  obj {X} (i : Wire X) : D.Obj (draw i i (aid X))
  inj {X Y} (i : Wire X) (j : Wire Y) : Function.Injective (draw i j)
  full {X Y} (i : Wire X) (j : Wire Y) (x : D.R) :
    draw j j (aid Y) * x = x → x * draw i i (aid X) = x →
    ∃ f : Mor X Y, draw i j f = x
  every (X) : Nonempty (Wire X)
  covers {p} : D.Obj p → ∃ (X : C) (i : Wire X), draw i i (aid X) = p
  one : Wire (tUnit C)
  join {X Y} : Wire X → Wire Y → Wire (X ⊗ₒ Y)
  unit : draw one one (aid _) = D.e
  tensor {X Y X' Y'} (i : Wire X) (j : Wire Y) (u : Wire X') (v : Wire Y')
    (f : Mor X Y) (g : Mor X' Y') :
    D.t (draw i j f) (draw u v g) = draw (join i u) (join j v) (f ⊗ₐ g)
  unitor : draw (join one one) one (tLUnit _).hom = D.e

namespace Display

variable {C : Venue O} {D : Draft O} (S : Display C D)

def cover : Cover D.R where
  I := Σ X, S.Wire X
  e i := S.draw i.2 i.2 (aid i.1)
  units x := by
    obtain ⟨p, h, hx, _⟩ := D.units x x
    obtain ⟨X, i, rfl⟩ := S.covers h
    exact ⟨⟨X, i⟩, hx⟩

theorem idem {X} (i : S.Wire X) :
    S.draw i i (aid X) * S.draw i i (aid X) = S.draw i i (aid X) :=
  D.idem (S.obj i)

end Display

end OAI.NumberTheory.Langlands.BlochKato.Price.Venue
