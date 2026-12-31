module

public import OAI.NumberTheory.Langlands.DG.Cell.UnitLift
public import OAI.NumberTheory.Langlands.DG.Cell.CounitLift
public import OAI.NumberTheory.Langlands.DG.Cell.TestShift
public import OAI.NumberTheory.Langlands.DG.Cell.PostTri
public import OAI.NumberTheory.Langlands.DG.Cell.Comp
public import OAI.NumberTheory.Langlands.DG.Cell.Range

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Cell

open Shape

variable {K : Shape}


open CategoryTheory

variable {C : DGCat} {D : DGCat} (F : Strict C D) [Stable C]

theorem exists_reflect (X : Diag K D) (Y : K.Obj → C.Obj)
    (u : ∀ i, X.ob i ⟶ F.obj (Y i)) (h : ∀ i, Unit F (u i)) :
    ∃ (y : Diag K C) (η : X ⟶ (F.post K).obj y),
      y.ob = Y ∧ ∀ i, atV η i ≍ u i := by
  choose v hv using fun i => D.π_surjective (u i)
  obtain ⟨b,η,pt⟩ := lift_unit F Y X v (.all _) trivial
    (fun i _ _ _ => unit_quasi F (by rw [hv]; exact h i) _ _)
  exact ⟨b.out,η,rfl, fun i => heq_of_eq ((pt i).trans (hv i))⟩

theorem exists_coreflect (X : Diag K D) (Y : K.Obj → C.Obj)
    (u : ∀ i, F.obj (Y i) ⟶ X.ob i) (h : ∀ i, Counit F (u i)) :
    ∃ (y : Diag K C) (η : (F.post K).obj y ⟶ X),
      y.ob = Y ∧ ∀ i, atV η i ≍ u i := by
  choose v hv using fun i => D.π_surjective (u i)
  obtain ⟨b,η,pt⟩ := lift_counit F Y X v (.all _) trivial
    (fun _ i _ _ => counit_quasi F (by rw [hv]; exact h i) _ _)
  exact ⟨b.out,η,rfl, fun i => heq_of_eq ((pt i).trans (hv i))⟩


theorem reflects {X : Diag K D} {Y : Diag K C}
    (η : X ⟶ (F.post K).obj Y)
    (h : ∀ i, Unit F (X := Y.ob i) (atV η i)) :
    Unit (F.post K) η := by
  obtain ⟨v,rfl⟩ := (K ⤇ D).π_surjective η
  intro z
  apply (unit_zero _ _ _).mp
  have t := Triangular.comp_post F (triangular_pre v ((F.post K).obj z))
  refine t.quasiIso ?_ 0
  intro i j
  exact unit_quasi F (v := (vert D i).zmap v) (by erw [← atV_π v]; exact h i) (z.ob j)

theorem coreflects {X : Diag K D} {Y : Diag K C}
    (η : (F.post K).obj Y ⟶ X)
    (h : ∀ i, Counit F (X := Y.ob i) (atV η i)) :
    Counit (F.post K) η := by
  obtain ⟨v,rfl⟩ := (K ⤇ D).π_surjective η
  intro z
  apply (counit_zero _ _ _).mp
  have t := Triangular.comp_post F (triangular_post v ((F.post K).obj z))
  refine t.quasiIso ?_ 0
  intro i j
  exact counit_quasi F (v := (vert D j).zmap v) (by erw [← atV_π v]; exact h j) (z.ob i)

end Cell
end OAI.NumberTheory.Langlands.DG
