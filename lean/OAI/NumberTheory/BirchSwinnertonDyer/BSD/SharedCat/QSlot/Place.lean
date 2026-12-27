module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.StripeSES
public import OAI.NumberTheory.BirchSwinnertonDyer.Sections

/-!
# Vertical steps on sections
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.SharedCat.QSlot
open P2

variable {I T C : Type*} [Finite I] [Category* C] [Abelian C]
variable [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {F : Sh I T C} {x y z : T} {ps qs rs : List (Cut T)}

def seat (F : Sh I T C) (x : T) (ps : List (Cut T)) : C :=
  (Γ (QSlot F ps)).obj x

def Step.arrow (h : Step F x ps y qs) : seat F x ps ⟶ seat F y qs :=
  (sections I C).map h.hom

@[simp]
theorem Step.arrow_id (h : Step F x ps x ps) : h.arrow = 𝟙 _ :=
  (congrArg (sections I C).map h.hom_id).trans ((sections I C).map_id _)

@[reassoc (attr := simp)]
theorem Step.arrow_trans (h : Step F x ps y qs) (k : Step F y qs z rs) :
    h.arrow ≫ k.arrow = (h.trans k).arrow :=
  ((sections I C).map_comp _ _).symm.trans (congrArg _ (h.hom_trans k))


theorem Step.arrow_eq_zero (h : Step F x ps y qs) {p : Cut T}
    (hk : Killed (QSlot F qs) p) (hxy : x+p ≤ y) : h.arrow = 0 := by
  unfold arrow
  rw [h.hom_eq_zero hk hxy]
  exact (sections I C).map_zero _ _

namespace Stripe

variable (h : Stripe x y ps qs rs) (reg : Regular F rs)
include h reg

omit [Finite I] in
private theorem const_ses :
    IsSES ((Functor.const T).map (h.fst.step (F:=F)).hom)
      ((Functor.const T).map h.snd.step.hom) :=
  .of_app fun _ => h.ses reg

theorem arrow_mono : Mono (h.fst.step (F:=F)).arrow :=
  have := (h.ses reg).mono
  inferInstanceAs (Mono ((sections I C).map _))

variable [LinearOrder I]

theorem arrow_exact :
    ExactPair (h.fst.step (F:=F)).arrow h.snd.step.arrow :=
  (h.const_ses reg).exact_Γ x

theorem arrow_ses (hc : Concentrated (QSlot F ps) x) :
    IsSES (h.fst.step (F:=F)).arrow h.snd.step.arrow :=
  (h.const_ses reg).ses_Γ (d:=x) hc

end Stripe
end BSD.SharedCat.QSlot

end OAI.NumberTheory.BirchSwinnertonDyer
