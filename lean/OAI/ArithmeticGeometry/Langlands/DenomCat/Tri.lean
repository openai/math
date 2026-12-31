module

public import OAI.CategoryTheory.Langlands.SwapRight

/-!
# Portable spectators

A spectator is an auxiliary wire behind a principal wire.
We use right-associated composition, and left-associated tensor
on the little crossing diagrams here (write Puv for (P u) v).
-/

@[expose] public section

namespace OAI.ArithmeticGeometry.Langlands.DenomCat

open CategoryTheory.Langlands NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Tensor C] {P Q R u v w : C}

/-- Swap the two spectators. -/
abbrev sw (P u v : C) := (tSwapRight P u v).hom

/-- After f then g the middle spectator v was just carried along.
h is the clearing of that spectator. -/
def Tri (f : Mor (P ⊗ₒ v) (Q ⊗ₒ u)) (g : Mor (Q ⊗ₒ w) (R ⊗ₒ v))
    (h : Mor (P ⊗ₒ w) (R ⊗ₒ u)) : Prop :=
  f ▷ₐ w ≫ₐ sw .. ≫ₐ g ▷ₐ u = sw .. ≫ₐ h ▷ₐ v ≫ₐ sw ..

/-- Braid-compatible action swapping the hidden and external spectators. -/
structure Swap (s : Mor (P ⊗ₒ u) (P ⊗ₒ u)) : Prop where
  tri : Tri s s s
  inv : s ≫ₐ s = aid _

def Realizes (s : Mor (P ⊗ₒ u) (P ⊗ₒ u)) {D} (e : IsoA (D ⊗ₒ u) P) : Prop :=
  e.hom ▷ₐ u ≫ₐ s = sw .. ≫ₐ e.hom ▷ₐ u

def Slide (f : Mor (P ⊗ₒ u) (Q ⊗ₒ u)) : Prop :=
  f ▷ₐ u ≫ₐ sw .. = sw .. ≫ₐ f ▷ₐ u

end OAI.ArithmeticGeometry.Langlands.DenomCat
