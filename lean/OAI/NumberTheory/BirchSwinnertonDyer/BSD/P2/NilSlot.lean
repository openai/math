module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Descends

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open CategoryTheory Limits SharedCat

variable {I J K : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable [Finite K] [LinearOrder K]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {V : Type*} [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
variable [Abelian C] [Abelian D] [Abelian E]

variable {X : Sh I T C} {Y : Sh J U D} {Z : Sh K V E}

omit [AddCommGroup T] [LinearOrder I] [IsOrderedAddMonoid T] in
private lemma id' : Γmap (𝟙 X) = 𝟙 _ :=
  (sectionsFunctor I T C).map_id X

namespace Txn

variable {F : C ⥤ D} {τ : TMap T U}
variable (S R : Txn F τ X Y)

lemma nilRel_iff : S.NatRel R (𝟙 _) (𝟙 _) ↔ R = S := by
  simp [NatRel,id']
  constructor
  · intro h; ext; exact h _
  · rintro rfl _; rfl


lemma nil_descends : S.Descends [] [] :=
  ⟨S,(nilRel_iff _ _).mpr rfl⟩

lemma nil_qslot : S.qslot S.nil_descends = S :=
  (S.nilRel_iff _).mp (S.natRel_π _)

end Txn

namespace Stack

variable {μ : BiAdd C D E} {τ : TMap₂ T U V}
variable (S R : Stack μ τ X Y Z)

lemma nilRel_iff : S.NatRel R (𝟙 _) (𝟙 _) (𝟙 _) ↔ R = S := by
  simp [NatRel,id']
  constructor
  · intro h; ext; exact h _ _
  · rintro rfl _ _; rfl


lemma nil_descends : S.Descends [] [] [] :=
  ⟨S,(nilRel_iff _ _).mpr rfl⟩

lemma nil_qslot : S.qslot S.nil_descends = S :=
  (S.nilRel_iff _).mp (S.natRel_π _)

end Stack
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
