module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Through.ThroughTxn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Obj.Vector

/-!
# Representing a wire comparison

Packaging coefficient change plus passage to represented objects.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P2.Obj
open SharedCat

variable {P Q : Type*} [Category* P] [Category* Q] [Preadditive Q]

/-- Composition with the representing functor. -/
@[instance_reducible]
def toReps (F : P ⥤ Q) : P ⥤ Obj Q := F ⋙ reps Q

lemma toReps_obj (F : P ⥤ Q) (X) : (toReps F).obj X = (reps Q).obj (F.obj X) := rfl

lemma toReps_map (F : P ⥤ Q) {X Y} (f : X ⟶ Y) :
    (toReps F).map f = (reps Q).map (F.map f) := rfl

variable [Preadditive P] (F : P ⥤ Q)

instance [F.Additive] : (toReps F).Additive := by unfold toReps; infer_instance

variable [HasVectors P] [HasVectors Q] [Vec.Push F]

instance : Vec.Push (toReps F) := Vec.pushComp F (reps Q)

omit [Preadditive P] in
lemma push_toReps {X} (v : Vec X) :
    Vec.push (toReps F) v = Vec.push (reps Q) (Vec.push F v) :=
  Vec.push_comp ..

instance [VectorSpan P] [VectorSpan Q] [(reps Q).Full] [(reps Q).Faithful]
    [Vec.SpanPush F] :
    Vec.SpanPush (toReps F) :=
  Vec.spanPush_comp ..

end BSD.P2.Obj

namespace BSD.P3.Through
open SharedCat P2

variable {I J : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
variable [Preadditive C] [Abelian D] [Abelian E]

variable {W : Pole ⥤ C} {X : Sh I T D} {Y : Sh J U E}
variable {F : C ⥤ D} {G : D ⥤ E} {τ : TMap Pole T} {σ : TMap T U}
variable (H : Through F τ W X) (R : Txn G σ X Y)

variable (desc : ∀ c : Cut Pole, R.Descends [τ.cut c] [σ.cut (τ.cut c)])

variable [HasVectors C] [HasVectors D] [HasVectors E]
variable [Vec.Push F] [Vec.Push G]

set_option backward.isDefEq.respectTransparency false in
lemma trans_pt_of_push (p x) [inst : Vec.Push (F ⋙ G)]
    (push : Vec.push (F ⋙ G) x = Vec.push G (Vec.push F x)) :
    (H.trans R desc).pt p x = R.pt (H.pt p x) := by
  simp [Txn.pt,Txn.vec,pt,push]

end BSD.P3.Through

end OAI.NumberTheory.BirchSwinnertonDyer
