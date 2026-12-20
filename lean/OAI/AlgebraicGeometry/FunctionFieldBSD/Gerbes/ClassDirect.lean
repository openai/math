module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Classes
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.IsPush
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank

/-!
# Direct image of a twisted class

Definition; used only for finite flat of constant rank with nonempty
target. We choose the class realizing the direct image if possible
(unique under those assumptions).
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{0}}

structure Hom.TCFinite (f : X ⟶ Y) : Prop where
  finite : IsFinite f
  flat : Flat f
  const : ∃ r, ∀ y, f.finrank y = r
  nonempty : Nonempty Y

def TC.Direct (f : X ⟶ Y) (A : X.TC) (B : Y.TC) : Prop :=
  ∃ F, B.rep.tb.IsPush f A.rep.tb F

def Hom.tcPush (f : X ⟶ Y) (A : X.TC) : Y.TC :=
  have : Nonempty Y.TC := ⟨1⟩
  Classical.epsilon (TC.Direct f A)

end AlgebraicGeometry.Scheme
