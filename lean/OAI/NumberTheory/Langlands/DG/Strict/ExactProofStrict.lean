module

public import OAI.NumberTheory.Langlands.DG.ChainLift.Lift
public import OAI.NumberTheory.Langlands.DG.Tri

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory

namespace Strict

variable {C D : DGCat} (F : Strict C D)

@[instance_reducible]
def liftChain : ChainLift F.h where
  app := F.map
  pi _ := rfl
  comp _ _ _ := by rw [F.map_comp]

theorem fullTri' [Stable C] [Stable D] {X Y Z : C.Obj} {f : X ⟶ Y} {g : Y ⟶ Z}
    {h : Z ⟶ C.S.obj X} (t : C.FullTri f g h) :
    D.FullTri (F.h.map f) (F.h.map g) (F.h.map h ≫ F.liftChain.cmp 1 X) := by
  obtain ⟨f,c,e,rfl,rfl,p⟩ := t
  refine ⟨_, F.cone c, F.h.mapIso e, rfl, (F.h.map_comp (C.π c.i) e.hom).symm,?_⟩
  change F.h.map e.hom ≫ _ = _
  rw [← Category.assoc,← F.h.map_comp,p,
    DGCat.Cone.boundary,DGCat.Cone.boundary,h_map_π,ChainLift.cmp,
    ← D.π_zcomp]
  erw [D.π_eq_homotopic]
  exact F.liftChain.cmp_boundary c

end Strict
end OAI.NumberTheory.Langlands.DG
