module

public import OAI.NumberTheory.Langlands.Derived.Presentation
public import OAI.NumberTheory.Langlands.Derived.Five
import OAI.NumberTheory.Langlands.TriCat.StableOrth

/-! Dévissage of full faithfulness. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Derived

open CategoryTheory Limits
open scoped Ac ZeroObject

variable {A : Ac.{0}} {C D : TriCat.{0}}

structure Sync (F : C ⥤ D) : Prop where
  exact : TriCat.Exact F
  bij {X Y X' Y' : C} : C.susp X X' → C.susp Y Y' → (BijHom F X Y ↔ BijHom F X' Y')

namespace Sync

variable {F : C ⥤ D} [F.Additive] (s : Sync F)
include s

lemma left (Y : C) :
    C.Stable (fun X => ∀ n, BijHom F X (C.shift Y n)) := by
  apply TriCat.Stable.of_susp
  · intro n
    exact ⟨fun _ _ _ => (isZero_zero C).eq_of_src ..,
      fun _ => ⟨0, (s.exact.isZero (isZero_zero C)).eq_of_src ..⟩⟩
  · exact fun t => ⟨fun x n => (s.bij t (C.susp_shift Y n)).mpr (x _),
      fun x n => (s.bij t (C.susp_shift' Y n)).mp (x _)⟩
  · intro X W Z e x z n
    exact five s.exact e (C.shift_one X) (C.shift_neg_one Z) (x n) (z n)
      ((s.bij (C.shift_one X) (C.susp_shift' Y n)).mp (x _))
      ((s.bij (C.shift_neg_one Z) (C.susp_shift Y n)).mpr (z _))

lemma right : C.Stable (fun Y => ∀ X, BijHom F X Y) := by
  apply TriCat.Stable.of_susp
  · exact fun X => ⟨fun _ _ _ => (isZero_zero C).eq_of_tgt ..,
      fun _ => ⟨0, (s.exact.isZero (isZero_zero C)).eq_of_tgt ..⟩⟩
  · exact fun t => ⟨fun y X => (s.bij (C.shift_one X) t).mpr (y _),
      fun y X => (s.bij (C.shift_neg_one X) t).mp (y _)⟩
  · intro X Y Z e x z W
    exact five_right s.exact e (C.shift_one X) (C.shift_neg_one Z) (x W) (z W)
      ((s.bij (C.shift_neg_one W) (C.shift_one X)).mp (x _))
      ((s.bij (C.shift_one W) (C.shift_neg_one Z)).mpr (z _))

lemma devissage {i : A ⥤ C} (g : Generates i)
    (h : ∀ X Y n, BijHom F (i.obj X) (C.shift (i.obj Y) n)) :
    F.Full ∧ F.Faithful := by
  have all : ∀ Y X, BijHom F X Y := by
    apply g _ s.right
    intro Y X
    simpa using g _ (s.left (i.obj Y)) (fun U => h U Y) X 0
  exact ⟨⟨fun {_ _} => (all ..).2⟩, ⟨fun {_ _} => (all ..).1⟩⟩

end Sync

end OAI.NumberTheory.Langlands.Derived
