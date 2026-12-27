module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlotDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Reps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Compare
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.LocalHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.Shift

/-!
# Backing up along two changes of category

A transaction followed by evaluation, jointly faithful on representatives.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Incidence
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat QSlot
open scoped Cut

universe v
variable {P : Type*} [Category.{v} P] [Preadditive P]
variable {I J T U : Type} [AddCommGroup T] [AddCommGroup U] [Preorder T] [Preorder U]
  [IsOrderedAddMonoid T] [IsOrderedAddMonoid U] [Finite I] [Finite J]
variable {C A : Type*} [Category* C] [Abelian C] [Category* A] [Limits.HasZeroMorphisms A]

private lemma test (Q : Obj P ⥤ A) [Q.PreservesZeroMorphisms]
    [(reps P ⋙ Q).Faithful]
    {X Y : Obj P} (hx : (reps P).essImage X) (hy : (reps P).essImage Y)
    (f : X ⟶ Y) (h : Q.map f = 0) : f = 0 := by
  obtain ⟨x,⟨i⟩⟩ := hx
  obtain ⟨y,⟨j⟩⟩ := hy
  obtain ⟨k,hk⟩ := (reps _).map_surjective (i.hom ≫ f ≫ j.inv)
  have z : k = 0 := (reps P ⋙ Q).map_injective (by simp [hk,h])
  rw [← cancel_mono j.inv, ← cancel_epi i.hom, ← hk,z]
  simp

variable [LinearOrder I] [LinearOrder J]
variable {W : Type} [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W] [IsDirectedOrder W]
variable {X : Sh I T (Obj P)} {Y : Sh J U C} {r : RayData I W T}
variable {e : TMap T U} {g : Cut T} {F : Obj P ⥤ C}

-- On high sections, faithfulness on representatives detects vanishing of the transition maps.
lemma observe (t : Txn F e X Y) (Q : C ⥤ A)
    [F.PreservesZeroMorphisms] [Q.PreservesZeroMorphisms]
    (faithful : (reps P ⋙ F ⋙ Q).Faithful)
    (hx : IsPMat r X)
    (k : Killed (Γ Y ⋙ Q) (e.cut g)) : Killed X g := by
  have z : Killed (Γ X ⋙ F ⋙ Q) g :=
    (k.reindex _).of_iso (Functor.isoWhiskerRight t.iso.symm Q)
  apply hx.toIsSheaf.killed_of_high
  filter_upwards [hx.repr_high, (r.high_shift (-g.val)).eventually hx.repr_high] with d hd h'
  rw [← sub_eq_add_neg] at h'
  exact test (F ⋙ Q) h' hd _ (z d)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Incidence
