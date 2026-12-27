module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice.Basic

/-! # Change of category for recurrence inputs -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Sys
open CategoryTheory

variable {P : Config} {C : Type*} [Category* C] {D : Type*} [Category* D]
variable (F : C ⥤ D)
variable {X Y : Sys P C}

private lemma step_map (X : Sys P C) {a b} (e : Step P a b) :
    F.map (X.step e) = (X.map F).step e := by cases e <;> rfl

@[instance_reducible] def Hom.map (f : X ⟶ Y) : X.map F ⟶ Y.map F where
  app a := F.map (f.app a)
  naturality e := by
    rw [← step_map, ← step_map]
    exact (F.map_comp ..).symm.trans ((congrArg F.map (f.naturality e)).trans (F.map_comp ..))

@[instance_reducible] def compare (X : Sys P C) (G : C ⥤ D) (η : F ⟶ G) :
    X.map F ⟶ X.map G where
  app a := η.app (X.obj a)
  naturality e := by rw [← step_map, ← step_map]; exact η.naturality _


variable [Preadditive C] [Preadditive D] [F.Additive]

theorem Laws.map (l : X.Laws) : (X.map F).Laws where
  toLaws := l.toLaws.map F
  section_direct h := by
    dsimp only [Sys.map, Slice.map]
    rw [← F.map_comp, l.section_direct, F.map_id]
  direct_arr h h' f g hc := by
    dsimp only [Sys.map, Slice.map]
    rw [← F.map_comp, ← F.map_comp, l.direct_arr h h' f g hc]
  direct_cut h _ hs := by
    dsimp only [Sys.map, Slice.map]
    rw [← F.map_comp, ← F.map_comp, l.direct_cut h hs]
  direct_comm h h' f g := by
    dsimp only [Sys.map]
    rw [← F.map_comp, ← F.map_comp, l.direct_comm h h' f g]
  branch_cut h _ hs := by
    dsimp only [Sys.map, Slice.map]
    rw [← F.map_comp, ← F.map_comp, l.branch_cut h hs]
  arr_branch h f g gr face center h' sh hw := by
    dsimp only [Sys.map, Slice.map]
    rw [← F.map_comp, ← F.map_comp, ← F.map_comp,
      l.arr_branch h f g gr face center h' sh hw]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Sys
