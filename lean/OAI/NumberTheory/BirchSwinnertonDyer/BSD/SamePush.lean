module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn.Same
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Obj.Vector
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canon

/-!
# Equality of pointed functors

For using strict identities with vector conventions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.Vec
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
variable [HasVectors C] [HasVectors D] [HasVectors E]

/-- Equality of functors and pointed structures. -/
inductive SamePush (F : C ⥤ D) [Push F] :
    (G : C ⥤ D) → [Push G] → Prop where
  | refl : SamePush F F

lemma Push.unit_injective {F : C ⥤ D} :
    Function.Injective (fun p : Push F => @Vec.push _ _ _ _ _ _ _ F p Vec.one) := by
  rintro ⟨e,u,h⟩ ⟨f,v,k⟩ eq
  change u one = v one at eq
  have a : e = f := Iso.ext (by simpa [h,k] using congrArg Vec.hom eq)
  subst f
  have b : (@u) = (@v) := by
    funext X x
    exact ext ((h x).trans (k x).symm)
  subst v
  rfl

namespace SamePush
variable {F G H : C ⥤ D} [Push F] [Push G] [Push H]

lemma of_unit (e : F = G) (unit : HEq (push F one) (push G one)) :
    SamePush F G := by
  subst G
  have := Push.unit_injective (eq_of_heq unit)
  cases this
  exact .refl

lemma eq (h : SamePush F G) : F = G := by cases h; rfl

lemma symm (h : SamePush F G) : SamePush G F := by cases h; exact .refl

lemma trans (h : SamePush F G) (k : SamePush G H) : SamePush F H := by cases h; exact k

attribute [local instance] pushComp pushId

lemma comp {L M : D ⥤ E} [Push L] [Push M] (h : SamePush F G) (k : SamePush L M) :
    SamePush (F ⋙ L) (G ⋙ M) := by cases h; cases k; exact .refl

lemma id_comp (F : C ⥤ D) [Push F] : SamePush (𝟭 C ⋙ F) F :=
  of_unit rfl .rfl

lemma comp_id (F : C ⥤ D) [Push F] : SamePush (F ⋙ 𝟭 D) F :=
  of_unit rfl .rfl

open P2

universe h
variable {P Q R : Type*} [Category.{h} P] [Category.{h} Q] [Category.{h} R]
    [Preadditive P] [Preadditive Q] [Preadditive R]
    [HasVectors P] [HasVectors Q] [HasVectors R]

lemma change {U V : P ⥤ Q} [Push U] [Push V] [U.Additive] [V.Additive]
    (h : SamePush U V) : SamePush (Obj.change U) (Obj.change V) := by
  cases h; exact .refl

lemma change_id (P : Type*) [Category* P] [Preadditive P] [HasVectors P] :
    SamePush (Obj.change (𝟭 P)) (𝟭 _) :=
  of_unit Obj.change_id (heq_of_eq (Obj.vec_change_id one))

lemma change_comp (U : P ⥤ Q) (V : Q ⥤ R) [Push U] [Push V] [U.Additive] [V.Additive] :
    SamePush (Obj.change (U ⋙ V)) (Obj.change U ⋙ Obj.change V) :=
  of_unit (Obj.change_comp _ _) (heq_of_eq (Obj.vec_change_comp U V one))

end SamePush
end BSD.Vec

namespace BSD.P2.Txn
open SharedCat

variable {I J : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable [HasVectors C] [HasVectors D]
variable {F G : C ⥤ D} [Vec.Push F] [Vec.Push G] {τ σ : TMap T U}
variable {X : Sh I T C} {Y : Sh J U D}

lemma Same.pt {s : Txn F τ X Y} {t : Txn G σ X Y} (h : s.Same t)
    (k : Vec.SamePush F G) (p : Pt X) :
    s.pt p = t.pt p := by
  cases k
  cases h.tm
  rw [h.eq]

end BSD.P2.Txn

end OAI.NumberTheory.BirchSwinnertonDyer
