module

public import OAI.NumberTheory.Langlands.AdditiveTensorCategories

/-!
# Premonoidal calculus

This file is particularly for arrows enlarged with spectators, where one can tensor
in *separate* variables but there are collisions if acting arrows overlap in spectator
support (Paper 4, "stores"; also batteries etc.).

We formulate this with an additive functor `F : AF N C` from a passive or neutral
symmetric tensor category `N` into an active category `C`. An `Active F` structure is an
extension of the tensor product on objects to active arrows, functorial in each variable
separately and respecting the coherence isomorphisms. There is no interchange law
requiring left and right actions to commute; passive arrows are central (their actions
commute with active arrows acting on the opposite side).

We do *not* impose a tensor structure on `C`; only arrows between objects in the image
of `F` are involved. This allows e.g. `C` to be a larger abelian category, `F` non-faithful
or not injective on objects.

## API

Given `A : Active F`:
* `A.wr f Y` is the right whiskering,
* `A.wl X g` is the left whiskering, determined by conjugation via the symmetry,
* `A.map f g` applies `f` then `g`,
* `A.Commute f g` when this agrees with the opposite composite.

No typeclass search. To use tensor notation `open scoped OAI.NumberTheory.Langlands.Ac`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {N C : Ac} [Tensor N]

/-- Coherent action on active arrows. -/
structure Active (F : AF N C) where
  /-- Whisker right. -/
  wr : ∀ {X X'}, Mor (F X) (F X') → (Y : N) → Mor (F (X ⊗ₒ Y)) (F (X' ⊗ₒ Y))
  wr_seq : ∀ {X X' X''} (f : Mor (F X) (F X')) (g : Mor (F X') (F X'')) Y,
    wr (f ≫ₐ g) Y = wr f Y ≫ₐ wr g Y
  wr_add : ∀ {X X'} (f g : Mor (F X) (F X')) Y, wr (f + g) Y = wr f Y + wr g Y
  wr_passive : ∀ {X X'} (f : Mor X X') Y, wr (F.map f) Y = F.map (f ▷ₐ Y)
  wr_natural : ∀ {X X' Y Y'} (f : Mor (F X) (F X')) (g : Mor Y Y'),
    wr f Y ≫ₐ F.map (X' ◁ₐ g) = F.map (X ◁ₐ g) ≫ₐ wr f Y'
  wr_unit : ∀ {X X'} (f : Mor (F X) (F X')),
    wr f (tUnit N) ≫ₐ F.map (tRUnit X').hom = F.map (tRUnit X).hom ≫ₐ f
  wr_assoc : ∀ {X X'} (f : Mor (F X) (F X')) Y Z,
    wr (wr f Y) Z ≫ₐ F.map (tAssoc X' Y Z).hom =
      F.map (tAssoc X Y Z).hom ≫ₐ wr f (Y ⊗ₒ Z)

namespace Active

variable {F : AF N C} (A : Active F) {X X' Y Y' : N}

/-- Whisker left, by conjugation. -/
def wl (X : N) (g : Mor (F Y) (F Y')) : Mor (F (X ⊗ₒ Y)) (F (X ⊗ₒ Y')) :=
  F.map (tBraid X Y).hom ≫ₐ A.wr g X ≫ₐ F.map (tBraid X Y').inv

/-- Ordered action: first `f`, then `g`. -/
def map (f : Mor (F X) (F X')) (g : Mor (F Y) (F Y')) :
    Mor (F (X ⊗ₒ Y)) (F (X' ⊗ₒ Y')) :=
  A.wr f Y ≫ₐ A.wl X' g

/-- `f` on the left and `g` on the right yield the same arrow regardless of order. -/
def Commute (f : Mor (F X) (F X')) (g : Mor (F Y) (F Y')) : Prop :=
  A.wr f Y ≫ₐ A.wl X' g = A.wl X g ≫ₐ A.wr f Y'

/-- All-passive action. -/
def id (N : Ac) [Tensor N] : Active (AF.id N) where
  wr f Y := f ▷ₐ Y
  wr_seq f g Y := Langlands.wr_seq f g Y
  wr_add f g Y := SemTensor.add_tMap f g _
  wr_passive _ _ := rfl
  wr_natural f g := (wr_seq_wl f g).trans (wl_seq_wr f g).symm
  wr_unit f := Tensor.tRUnit_nat f
  wr_assoc f Y Z := by
    simpa only [AF.id, tMap_aid] using SemTensor.tAssoc_nat f (aid Y) (aid Z)

end Active
end OAI.NumberTheory.Langlands
