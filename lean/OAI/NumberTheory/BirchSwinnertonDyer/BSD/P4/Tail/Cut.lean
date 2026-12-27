module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.System
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Guard

/-!
# Convention for the subdivision square

Parent to left is horizontal. See `Guard`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail

open CategoryTheory
open BSD.P3.Stars

universe v u

variable {ι G : Type} [Group G] {p : Aster ι G → Prop}
  {C : Type u} [Category.{v} C]

def cut (c : BinaryCut ι G) (h : c.Within p) : Square (Subtype p) where
  X₁ := ⟨_, h.parent⟩
  X₂ := ⟨_, h.left⟩
  X₃ := ⟨_, h.right⟩
  X₄ := ⟨_, h.meet⟩
  f₁₂ := homOfLE c.toLeft
  f₁₃ := homOfLE c.toRight
  f₂₄ := homOfLE c.leftMeet
  f₃₄ := homOfLE c.rightMeet
  fac := Subsingleton.elim _ _

def cutSquare (c : BinaryCut ι G) (h : c.Within p) (X : Subtype p ⥤ C) : Square C :=
  (cut c h).map X

def cutMap (c : BinaryCut ι G) (h : c.Within p)
    {X Y : Subtype p ⥤ C} (f : X ⟶ Y) :
    cutSquare c h X ⟶ cutSquare c h Y :=
  f.mapSquare.app (cut c h)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail
