module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Spool

/-!
# Tint
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera

open CategoryTheory Limits Filter UpperHalfPlane
open LatticeModifications Replay ArithmeticGeometry.Langlands.Slot
open scoped Ac


variable {K : Ac.{0}} [Tensor K] {S : Store} {W : Stock K S} {x : K} {M A : Type}


structure Tint (W : Stock K S) (C : Type) [SmallCategory C] [Preadditive C] where
  obj : K → C
  send {X Y} : W.arr X Y → (obj X ⟶ obj Y)
  send_aid (X) : send (aid (W.F X)) = 𝟙 _
  send_seq {X Y Z} (f : W.arr X Y) (g : W.arr Y Z) :
    send (f ≫ₐ g) = send f ≫ send g
  send_add {X Y} (f g : W.arr X Y) :
    send (f + g) = send f + send g

namespace Tint

def Rates {C : TriCat.{0}} (T : Tint W C) (q : Price C) (d : ℝ) : Prop :=
  ∀ X, q.Icc 0 0 (T.obj X) ∧ q.mass (T.obj X) ≤ d * W.rank X

variable {C : Type} [SmallCategory C] [Preadditive C] (T : Tint W C)

/-- Row incarnation. Wire to viewer direction. -/
def Shows {X Y : K} {U V : C} (i : T.obj X ≅ U)
    (f : M → W.arr X Y) (g : M → (U ⟶ V)) : Prop :=
  ∃ j : T.obj Y ≅ V, ∀ m, T.send (f m) ≫ j.hom = i.hom ≫ g m

def Reads {X Y : K} {U V : C} (i : T.obj X ≅ U)
    (f : W.arr X Y) (g : U ⟶ V) : Prop :=
  ∃ j : T.obj Y ≅ V, T.send f ≫ j.hom = i.hom ≫ g
