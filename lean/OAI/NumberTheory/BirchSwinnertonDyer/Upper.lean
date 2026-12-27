module
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# A fragment of AB5

Here we ask continuity of inverse images of subobjects for arbitrary
directed joins, without requiring the category itself to have any
filtered colimits.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

universe v u

namespace BSD.SharedCat

class SubobjectUpper (C : Type u) [Category.{v} C] [Abelian C] [SubobjectComplete C] :
    Prop where
  pull_sSup {X Y : C} (f : X ⟶ Y) (s : Set (Subobject Y)) (hs : s.Nonempty)
      (hd : DirectedOn (· ≤ ·) s) :
      (sSup s).pull f = sSup ((Subobject.pull f) '' s)

end BSD.SharedCat

namespace CategoryTheory.Subobject
open _root_.CategoryTheory.Subobject
open BSD.SharedCat

variable {C : Type u} [Category.{v} C] [Abelian C] [SubobjectComplete C] [SubobjectUpper C]
  {X Y : C} {ι : Sort*}

lemma pull_iSup_of_directed [Nonempty ι] (f : X ⟶ Y) (T : ι → Subobject Y)
    (h : Directed (· ≤ ·) T) :
    pull f (⨆ i, T i) = ⨆ i, pull f (T i) := by
  rw [iSup, SubobjectUpper.pull_sSup f _ (Set.range_nonempty _) h.directedOn_range,
    ← Set.range_comp]
  rfl

lemma inf_iSup_of_directed (S : Subobject X) (T : ι → Subobject X)
    (h : Directed (· ≤ ·) T) :
    S ⊓ (⨆ i, T i) = ⨆ i, S ⊓ T i := by
  cases isEmpty_or_nonempty ι
  · rw [iSup_of_empty, iSup_of_empty, inf_bot_eq]
  have e (A : Subobject X) : S ⊓ A = push S.arrow (pull S.arrow A) := by
    rw [push_pull, ← push_top, push_arrow_top]
  simp only [e, pull_iSup_of_directed _ _ h, push_iSup]

end CategoryTheory.Subobject

end OAI.NumberTheory.BirchSwinnertonDyer
