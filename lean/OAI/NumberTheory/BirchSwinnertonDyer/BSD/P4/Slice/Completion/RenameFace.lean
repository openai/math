module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice.Laws.Subdivision
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rename
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.RenameFace

/-!
# Restricting the completion along relabeled axes

Wrapper on `Stars.FaceLimit.rename`, comparing sector actions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice

open P3.Stars CategoryTheory Limits
universe v u

variable {ι : Type} {p : Aster ι Unit → Prop}
variable {C : Type u} [Category.{v} C]

variable [Preadditive C]
variable {κ : Type} {q : Aster κ Unit → Prop}
variable {B : Base ι Unit} {D : Base κ Unit}
variable {X Y : Slice q C} {l : X.Laws} {m : Y.Laws}

namespace Completion

/-- Restrict formal faces along an axes relabeling.
The window domain can decrease in the process. -/
@[instance_reducible]
def rename (F : Completion l) (R : Renaming p q)
    (dp : Domain B p) (dq : Domain D q)
    (axes : B.axes = R.e ⁻¹' D.axes) :
    Completion (l.rename R) where
  diagram := {
    obj I := F.diagram.obj (I.map R.e)
    map f := F.diagram.map (homOfLE (Finset.map_subset_map.mpr f.le))
    map_id _ := F.diagram.map_id _
    map_comp f g := F.diagram.map_comp (R.faces.map f) (R.faces.map g)
  }
  proj a h := F.eval (Test.rename a R) (Finset.map_subset_map.mpr h)
  __ := FaceLimit.rename F R dp dq axes l.subdivision

variable (F : Completion l) (R : Renaming p q)
variable (dp : Domain B p) (dq : Domain D q) (axes : B.axes = R.e ⁻¹' D.axes)
variable {I : Finset ι}

lemma rename_eval (a : Test p) (h : I ⊆ a.face) :
    (F.rename R dp dq axes).eval a h =
      F.eval (a.rename R) (Finset.map_subset_map.mpr h) := rfl

lemma rename_sector {s} (hs : IsSector I s) :
    ((F.rename R dp dq axes).sector I).cut s =
      (F.sector (I.map R.e)).cut (renameSector R.e s) := by
  refine (F.rename R dp dq axes).eval_ext fun a h => ?_
  rw [sector_eval _ hs,rename_eval]
  exact (F.sector_eval (hs.rename R.e) _ _).symm

lemma rename_morph (G : Completion m) (f : X ⟶ Y) (I : Finset ι) :
    ((F.rename R dp dq axes).morph (G.rename R dp dq axes) (f.rename R)).app I =
      (F.morph G f).app (I.map R.e) := by
  refine (G.rename R dp dq axes).eval_ext fun a h => ?_
  rw [morph_eval,rename_eval,rename_eval]
  exact (F.morph_eval G f _ _).symm

end Completion
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice
