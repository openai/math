module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Projective

/-!
# A matrix sheaf from wide data

We make the choice independent of any laws assumed for the wide data,
and in particular independent of any order on the axes used for Čech.
Only used when the extension exists.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Filter

namespace BSD.P2
open SharedCat

variable {I : Type*} [Finite I]

namespace RayData

variable {W : Type} [AddCommGroup W] [PartialOrder W]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {C : Type*} [Category* C] [Abelian C] [HasColimitsOfShape (Cut W) C]

variable (r : RayData I W T) (p : T → Prop) (F : Subtype p ⥤ C)

@[expose] def Extends (X : Sh I T C) : Prop :=
  r.IsSheaf X ∧ Nonempty (includePred p ⋙ Γ X ≅ F)
@[expose] def Extendible : Prop := ∃ X, r.Extends p F X

open scoped Classical ZeroObject in
def extension : Sh I T C :=
  if h : r.Extendible p F then h.choose else 0

variable {r p F}

theorem Extendible.extends_extension (h : r.Extendible p F) :
    r.Extends p F (r.extension p F) := by
  unfold extension
  rw [_root_.dite_eq_left h]
  exact h.choose_spec

theorem Extendible.isSheaf_extension (h : r.Extendible p F) :
    r.IsSheaf (r.extension p F) := h.extends_extension.1

def Extendible.Γiso (h : r.Extendible p F) :
    includePred p ⋙ Γ (r.extension p F) ≅ F :=
  h.extends_extension.2.some

end RayData


variable {P S : Type*} {W : Type}
variable [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
variable [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
variable [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]
variable {B : Type*} [Category* B] [Preadditive B]

@[expose]
def Atlas.matrix (A : Atlas P) (hi : I → W) (X : WideTwist P S hi ⥤ B) :
    Sh I (Twist I P S) (Obj B) :=
  (A.rays I S).extension (Twist.WideWith hi) (X ⋙ reps B)
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
