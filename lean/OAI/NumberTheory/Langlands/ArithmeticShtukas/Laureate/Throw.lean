module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Offer

/-!
# Cell transport
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open CategoryTheory DG
open DG.Brand Hall

variable {I : Type} {X Y : Pier}
variable {K : Ac.{0}} [Tensor K] {R : Store.{0}} {V : Stock K R} {Z Z' : Type}
variable {x : Z → K → X.A.Obj} {y : Z' → K → Y.A.Obj}
variable {f : Leg X Y} {κ : I → Hue V x X.η} {τ : I → Hue V y Y.η}

/-- Where each cell and color arrow goes, and a calibration word. -/
structure Throw (V : Stock K R) (Z : Type) {A : DGCat.{0}} (y : Z' → K → A.Obj) where
  dest : Z → Z'
  aim : Z → K → K
  send (z : Z) {B C} : V.arr B C → V.arr (aim z B) (aim z C)
  hop : Z → K → Brand A.Obj

namespace Throw

variable (d : Throw V Z y)

abbrev obj (z : Z) (A : K) := y (d.dest z) (d.aim z A)

/-- Path from image of the pinned cell to pinned destination. -/
def path (x : Z → K → X.A.Obj) (f : Leg X Y) (z : Z) (A : K) : Brand Y.O.Obj :=
  (vertex (x z A) f.tag)⁻¹ * push Y.η (d.hop z A)

/-- Source cells go to destination cells; color action on pinned cells is
transported as indicated. -/
structure Lands (κ : I → Hue V x X.η) (f : Leg X Y) (τ : I → Hue V y Y.η) : Prop where
  fits (z A) : Fits (d.hop z A) (f.a.ob (x z A)) (d.obj z A)
  pin (i z) {A B} (h : V.arr A B) :
    Across (d.path x f z A) (d.path x f z B) (f.o.h.map ((κ i).act z h))
      ((τ i).act (d.dest z) (d.send z h))

end Throw

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
