module

public import OAI.NumberTheory.Langlands.AG.Copies
public import OAI.NumberTheory.Langlands.AG.Wrap
public import OAI.NumberTheory.Langlands.AG.BranchShell
import OAI.NumberTheory.Langlands.AG.Semantics
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-!
# Finite palettes as shells
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG.palette

open Set _root_.CategoryTheory AG Space

variable {k : Type} [Field k] {A B : CommAlgCat.{0} k}
  {X Z : Space k} {f : Z ⟶ X} {α : Type}

/-- Multi-color palette as classifier of the branch of discrete copies. -/
structure Multi (f : Z ⟶ X) (α : Type) where
  mark : Z ×ₛ dots k α ⟶ palette f α
  classifier : IsClassifier (copies f α) mark (proj f α)
  pick {A : CommAlgCat.{0} k} : IsField A → ∀ (z : Z A) (i : α),
    Picked (mark.app ((leaf Z i).app z)) z i

lemma exists_multi [WrapAPI k] (h : Branch f) (α : Type) [Finite α] :
    Nonempty (Multi f α) := by
  have hd := branch_copies h α
  obtain ⟨w⟩ := WrapAPI.wrap hd
  obtain ⟨e,comm,p⟩ := iso_copies (WrapAPI.colorable h) (WrapAPI.colorable hd)
  refine ⟨⟨w.mark ≫ e.hom,?_,?_⟩⟩
  · refine w.classifier.base (a := 𝟙 _) (v := e.inv) (g := 𝟙 _) ?_ ?_ ?_
    · exact IsPullback.of_horiz_isIso (by simp)
    · exact IsPullback.of_horiz_isIso (by simp [←comm])
    · rw [Category.assoc,comm,w.comm]
  · intro A hA z i
    exact (p hA ..).mpr (w.picked _)

variable {G : GD X}

/-- Action on the copies. -/
def copyAction (P : G.Action f) (α : Type) : G.Action (copies f α) where
  act m w h := (P.act m w.1 h,w.2)
  app_act _ _ _ := P.app_act ..
  act_map _ _ _ _ := Prod.ext (P.act_map ..) rfl
  act_id _ _ _ := Prod.ext (P.act_id ..) rfl
  act_comp _ _ _ _ _ := Prod.ext (P.act_comp ..) rfl

lemma copy_fst (P : G.Action f) (α : Type) :
    (copyAction P α).Equivariant P G.refl prod.fst :=
  ⟨fun _ => rfl,fun _ _ _ => rfl⟩

namespace Multi

variable (u : Multi f α)

lemma over (w : (Z ×ₛ dots k α) A) :
    (proj f α).app (u.mark.app w) = f.app w.1 := by
  rw [←comp_app,u.classifier.w]; rfl

lemma picked (hA : IsField A) {x : palette f α A} {z : Z A} {i : α} :
    Picked x z i ↔ x = u.mark.app ((leaf Z i).app z) := by
  constructor
  · exact fun h => h.ext (u.pick hA z i)
  · rintro rfl
    exact u.pick hA z i

variable [Finite α]

lemma range_mark : range (ptMap u.mark) = cap f α := by
  apply Subset.antisymm
  · rintro _ ⟨w,rfl⟩
    induction w using Pt.inductionField
    rename_i K _ _ w
    have hA : IsField (CommAlgCat.of k K) := Field.toIsField K
    obtain ⟨i,z,rfl⟩ := exists_leaf hA w
    rw [ptMap_point]
    exact (u.pick hA z i).cap _
  · refine cap_subset fun _ hA x z i hx p => ?_
    rw [(u.picked hA).mp hx, ←ptMap_point]
    exact mem_range_self ..

lemma equivariant (P : G.Action f) :
    (copyAction P α).Equivariant (action P α) G.refl u.mark := by
  refine equivariant_of_picked (fun w => u.over w) ?_
  intro A hA m w z i e e' hx
  obtain ⟨j,z',rfl⟩ := exists_leaf hA w
  obtain ⟨rfl,rfl⟩ := hx.unique hA (u.pick hA z' j)
  exact u.pick hA (P.act m z e') i

end Multi

lemma closed_cap [WrapAPI k] (h : Branch f) (α : Type) [Finite α] :
    IsClosed (cap f α) := by
  obtain ⟨u⟩ := exists_multi h α
  rw [← u.range_mark]
  exact u.classifier.closedImm.pt.isClosed_range

lemma shell [WrapAPI k] (h : Branch f) (P : G.Action f) (α : Type) [Finite α] :
    IsShell (action P α) (cap f α) := by
  obtain ⟨u⟩ := exists_multi h α
  exact ⟨_,_,_,_,u.classifier,u.equivariant P,u.range_mark⟩

end OAI.NumberTheory.Langlands.AG.palette
