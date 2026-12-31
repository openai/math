module

public import OAI.NumberTheory.Langlands.DG.Cat
import OAI.NumberTheory.Langlands.DG.DGCat.Oct

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

universe u v

open CategoryTheory

/-- Transport strict cones. -/
def Strict.cone {C : DGCat.{u}} {D : DGCat.{v}} (F : Strict C D)
    {X Y} {f : C.Z X Y} (c : C.Cone f) : D.Cone (F.zmap f) where
  obj := F.obj c.obj
  i := F.zmap c.i
  p := F.map c.p
  j := F.map c.j
  q := F.map c.q
  p_deg := F.map.deg c.p_deg
  j_deg := F.map.deg c.j_deg
  q_deg := F.map.deg c.q_deg
  d_j := by
    rw [F.map.d,c.d_j,F.map_comp]
    rfl
  pi := (F.map_comp ..).symm.trans (by rw [c.pi,F.map_id])
  qj := (F.map_comp ..).symm.trans (by rw [c.qj,F.map_id])
  pj := (F.map_comp ..).symm.trans (by rw [c.pj]; exact map_zero _)
  qi := (F.map_comp ..).symm.trans (by rw [c.qi]; exact map_zero _)
  total := by
    show D.comp (F.map _) _ + _ = _
    rw [← F.map_comp, ← F.map_comp, ← map_add, c.total, F.map_id]

/-- Underlying TriCat. -/
@[reducible] def DGCat.triCat (C : DGCat) [Stable C] : TriCat where
  Obj := C.Obj
  tri := C.Tri
  comp' := by exact DGCat.Tri.comp_zero
  of_iso' := by exact DGCat.Tri.via_iso
  iso₁' := by exact DGCat.Tri.iso₁
  iso₂' := by exact DGCat.Tri.iso₂
  cone := by exact DGCat.Tri.cone_exists
  fiber := by exact DGCat.Tri.fiber_exists
  susp' := by exact DGCat.Tri.susp
  oct' := by exact DGCat.Tri.oct
  coct' := by exact DGCat.Tri.coct
  split := by exact DGCat.Tri.split

abbrev Exact {C : DGCat.{u}} {D : DGCat.{v}} [Stable C] [Stable D] (F : C.Obj ⥤ D.Obj) :=
  @TriCat.Exact C.triCat D.triCat F

theorem Strict.exact {C : DGCat.{u}} {D : DGCat.{v}} [Stable C] [Stable D] (F : Strict C D) :
    Exact F.h := by
  rintro X Y T f g ⟨f', c, e, rfl, rfl⟩
  exact ⟨_, F.cone c, F.h.mapIso e, rfl, (F.h.map_comp (C.π c.i) e.hom).symm⟩

end OAI.NumberTheory.Langlands.DG
