module

public import OAI.NumberTheory.BSD.C11.A.Twin.Defs
public import OAI.NumberTheory.BSD.C11.B.Box
public import OAI.NumberTheory.BSD.C10.Twins.Columns
public import OAI.NumberTheory.BSD.C10.Twins.Profile
public import OAI.NumberTheory.BSD.C10.Twins.Operators

/-!
# Displays

Simultaneous realization data. These are diagrams (`Twin`s),
one on each nonempty cube with coefficient, realized in a common Shop.
We don't compare diagrams on isomorphic cubes.
Rather we take *any* two of them; evaluating them (independently)
produces a horizontal model also on the product cube.
We also have witness assertions when facets match;
note the two inputs can be chosen independently to be the *neutral*.
Sheets (column copies) are allowed after all such tests.
The prefix comparisons are unary only.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10.Carrier

open ShaFiniteness Stage C11

variable {G : PhaseGroup} {D : Deck G} {ι : Type} {L : Stage} [L.Tensor] {s : D.Shop ι}
variable (P : Carrier L s.M)
variable {I J : Idx} {E F : L.Obj}

@[implicit_reducible] def blockEasel
    (e : Easel false s (P.cube I E)) (e' : Easel false s (P.cube J F)) :
    Easel false s (P.cube (I.sum J) (E ⊗ₒ F)) :=
  (e.tens e').pre (P.block I J E F).symm

namespace Profile
variable {P} (π : P.Profile)

def ShowsColumns [Nonempty I] (e : Easel false s (P.cube I E)) (x : QCol I)
    (V : s.B.Form e.y) : Prop :=
  ∀ (κ : Type) [Finite κ],
    Horizontal (π.D I (L.copies κ E)) (π.W I (L.copies κ E)) x
      (e.sheet (P.columns I E κ)).image (V.copies κ).D

def LitColumns [Nonempty I] (e : Easel false s (P.cube I E))
    {f} (r : s.toScreen.Rep f e.y) : Prop :=
  ∀ (κ : Type) [Finite κ] (a),
    (π.D I (L.copies κ E)).reg a →
      (Deck.Screen.Rep.pi (fun _ : κ => r)).Witness ((e.sheet (P.columns I E κ)).image a)

structure Display where
  t (I : Idx) [Nonempty I] (E : L.Obj) : Twin false s I (P.cube I E)
  valid (I : Idx) [Nonempty I] (E f x) : ∃ b, ((t I E).rep f x).Valid b
  witness (I : Idx) [Nonempty I] (E f x a) :
    (π.D I E).reg a → ((t I E).rep f x).Witness ((t I E).image a)

  lit (I : Idx) [Nonempty I] (E f x) :
    π.LitColumns (t I E).toEasel ((t I E).rep f x)
  lit₂ (I J : Idx) [Nonempty I] [Nonempty J] (E F f x x') :
    π.LitColumns (P.blockEasel (t I E).toEasel (t J F).toEasel)
      (((t I E).rep f x).tens ((t J F).rep f x'))

  shows (I : Idx) [Nonempty I] (E f x z) :
    π.ShowsColumns (t I E).toEasel (Twin.probe s.u x z) (((t I E).rep f x).form z)
  shows₂ (I J : Idx) [Nonempty I] [Nonempty J] (E F f x z f' x' z') :
    π.ShowsColumns (P.blockEasel (t I E).toEasel (t J F).toEasel)
      (Matrix.fromRows (Twin.probe s.u x z) (Twin.probe s.u x' z'))
      ((((t I E).rep f x).form z).tens (((t J F).rep f' x').form z'))

  claims (I : Idx) [Nonempty I] (E) (κ : Type) [Finite κ] (x) :
    let e := (t I E).sheet (P.columns I E κ)
    Sketch (π.D I (L.copies κ E)).reg e.image e.gen.defect
      ((((t I E).pic .hor x).form 1).copies κ).D
      ((((t I E).pic .ver x).form 1).copies κ).D

end Profile
end OAI.NumberTheory.BSD.C10.Carrier
