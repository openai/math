module

public import OAI.NumberTheory.Langlands.DG.DGCat.DGShift

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory

namespace DGCat

namespace Cone

variable {C : DGCat} {X Y} {f : C.Z X Y} (c : C.Cone f)

theorem ext_out {T} {x y : C.hom c.obj T}
    (hi : C.comp x c.i.1 = C.comp y c.i.1)
    (hj : C.comp x c.j = C.comp y c.j) : x = y := by
  rw [← C.comp_id x, ← C.comp_id y, ← c.total, map_add,map_add,
      ← C.assoc,hi, ← C.assoc x,hj,C.assoc,C.assoc]

theorem d_q : (C.hom _ _).d c.q = 0 := by
  apply c.ext_out
  · have e := C.d_comp c.i.1 c.q_deg
    rw [c.qi,map_zero,c.i.2.2,map_zero,smul_zero,add_zero] at e
    simpa using e.symm
  · have e := C.d_comp c.j c.q_deg
    rw [c.qj,C.d_id,c.d_j, ← C.assoc,c.qi,map_zero,LinearMap.zero_apply,
      smul_zero,add_zero] at e
    simpa using e.symm

def boundaryZ (s : C.Shift X 1) : C.Z c.obj s.obj :=
  ⟨C.comp s.to_ c.q,C.comp_deg s.to_deg c.q_deg,by
    change (C.hom _ _).d _ = 0
    rw [C.d_comp _ s.to_deg,s.d_to,c.d_q]; simp⟩

end Cone

abbrev S (C : DGCat) [Stable C] : C.Obj ⥤ C.Obj := (C.shiftF 1).h

def Cone.boundary {C : DGCat} [Stable C] {X Y} {f : C.Z X Y}
    (c : C.Cone f) : c.obj ⟶ C.S.obj X :=
  C.π (c.boundaryZ (C.shift X 1))

variable (C : DGCat) [Stable C]

/-- Full triangle with shift map, via a strict cone on a lift of the first map. -/
def FullTri {X Y Z : C.Obj} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ C.S.obj X) : Prop :=
  ∃ (f' : C.Z X Y) (c : C.Cone f') (e : c.obj ≅ Z),
    C.π f' = f ∧ C.π c.i ≫ e.hom = g ∧ e.hom ≫ h = c.boundary

variable {C}

theorem Cone.fullTri {X Y} {f : C.Z X Y} (c : C.Cone f) :
    C.FullTri (C.π f) (C.π c.i) c.boundary :=
  ⟨_, c, .refl _, rfl, Category.comp_id _, Category.id_comp _⟩

theorem FullTri.tri {X Y Z : C.Obj} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ C.S.obj X}
    (t : C.FullTri f g h) : C.Tri f g := by
  obtain ⟨_, c, e, rfl, rfl, _⟩ := t
  exact ⟨_, c, e, rfl, rfl⟩

theorem Tri.full {X Y Z : C.Obj} {f : X ⟶ Y} {g : Y ⟶ Z}
    (t : C.Tri f g) : ∃ h, C.FullTri f g h := by
  obtain ⟨_, c, e, rfl, rfl⟩ := t
  exact ⟨e.inv ≫ c.boundary, _, c, e, rfl, rfl, e.hom_inv_id_assoc _⟩

end DGCat
end OAI.NumberTheory.Langlands.DG
