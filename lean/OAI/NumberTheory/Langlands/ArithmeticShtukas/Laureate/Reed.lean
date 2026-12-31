module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Tune.Air
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Hue

/-!
# Wire telescope interface
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
open DG.Brand Press
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {R : Store.{0}} {V : Stock K R}
variable {S : Store.{0}} {W : Stock K S}
variable {D E : DGCat.{0}}

abbrev stem (W : Stock K S) (_ : Unit) := W.wearing

/-- Fits wire hue and already contains all plain wires. -/
structure Reed {j : Enh (Db W.C) (Db V.C)} (t : Hue V (stem W) j)
    (a : K → Brand (Db V.C).Obj) : Prop where
  fits (X) : Fits (a X) (V.wearing X) (j.ob (W.wearing X))
  across {X Y} (f : V.arr X Y) :
    Across (a X) (a Y) (printWire V f) (t.act () f)
  full {X Y} (f : W.arr X Y) : ∃ g : V.arr X Y,
    t.act () g = j.h.map (printWire W f)

variable {A C : DGCat.{0}} {x : Unit → K → A.Obj}

abbrev tune {m : Enh A D} (u : Hue V x m) : Tune V D :=
  ⟨fun X => m.ob (x () X), @u.act ()⟩

/-- Universal property of adding wire colors.
No pricing needed on solutions; require no-neg on the destination
wire values, and pointwise faithfulness of the witness functor. -/
structure Flute {j : Enh A C} (t : Hue V x j) : Prop where
  compare {D : DGCat.{0}} [Stable D]
    {m : Enh A D} {u : Hue V x m} (h : (tune u).Soft)
    {F G : Enh C D} {w z : Brand (Enh A D)} :
    t.To u F w → t.To u G z →
    ∃ a, Fits a F G ∧ pre j a * z = w

  lift {D E : DGCat.{0}} [Stable D] [Stable E]
    {m : Enh A D} {u : Hue V x m} (h : (tune u).Soft)
    {G : Enh D E} (inj : ∀ X Y, ∀ f g : (tune u).obj X ⟶ (tune u).obj Y,
      G.h.map f = G.h.map g → f = g)
    {H : Enh C E} {z : Brand (Enh A E)} :
    t.To (u.push G) H z →
    ∃ F w, t.To u F w

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
