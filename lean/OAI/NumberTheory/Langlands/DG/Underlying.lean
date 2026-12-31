module

public import OAI.NumberTheory.Langlands.DG.First
public import OAI.NumberTheory.Langlands.DG.Linear
public import OAI.NumberTheory.Langlands.DG.Chain.Homology

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

universe u
open CategoryTheory

variable {A C : DGCat.{0}} {D : DGCat.{u}}

namespace DGCat.Obj

variable (F : Enh C D) {X Y Z : C.Obj}

theorem arr_arm (x : C.Z X Y) :
    F.first.arr (C.π x) = F.arm (C.arrow_single x) := rfl

theorem arr_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    F.first.arr (f ≫ g) = F.first.arr f ≫ F.first.arr g := by
  obtain ⟨x,rfl⟩ := C.π_surjective f
  obtain ⟨y,rfl⟩ := C.π_surjective g
  rw [← C.π_zcomp, Chain.arr_π, Chain.arr_π, Chain.arr_π, ← D.π_zcomp]
  symm
  apply D.π_eq_iff.mpr
  refine ⟨F.second y.1 x.1, F.second_deg y.2.1 x.2.1, ?_⟩
  rw [F.second_relation y.2.1,y.2.2,x.2.2,second_zero_left,second_zero,sign_zero,
    one_smul,one_smul,sub_self,zero_sub,neg_sub]
  rfl

theorem arr_id (X : C.Obj) : F.first.arr (𝟙 X) = 𝟙 _ := by
  have : IsIso (F.first.arr (𝟙 X)) := by
    rw [← C.π_zid,arr_arm]
    exact F.arm_isIso (C.mark_single_id _)
  rw [← cancel_epi (F.first.arr (𝟙 X)), ← arr_comp, Category.id_comp, Category.comp_id]

/-- Underlying functor on homotopy categories. -/
@[instance_reducible]
def h : C.Obj ⥤ D.Obj where
  obj := F.ob
  map := F.first.arr
  map_id := F.arr_id
  map_comp := F.arr_comp

instance : F.h.Additive where
  map_add := map_add F.first.arr _ _

theorem h_map_π (x : C.Z X Y) :
    F.h.map (C.π x) = D.π (F.first.cycles 0 x) := rfl

theorem h_map_arm (x : C.Z X Y) :
    F.h.map (C.π x) = F.arm (C.arrow_single x) := F.arr_arm x

theorem comp_arm {K : Shape} (f : Diag K C) {i j} {a : K.edge i j} (ha : K.Arrow a) :
    (F.comp f).arm ha = F.h.map (f.arm ha) := by
  rw [arm,arm,h_map_π]
  exact congrArg D.π (Subtype.ext (F.comp_on_prim f ha.prim))

theorem comp_h_map (G : Enh A C) {U V : A.Obj} (x : U ⟶ V) :
    (F.comp G).h.map x = F.h.map (G.h.map x) := by
  obtain ⟨x,rfl⟩ := A.π_surjective x
  rw [h_map_arm,h_map_arm,comp_arm]

theorem comp_h (G : Enh A C) : (F.comp G).h = G.h ⋙ F.h :=
  Functor.hext (fun _ => rfl) (fun _ _ x => heq_of_eq (F.comp_h_map G x))

end DGCat.Obj

namespace DGCat

theorem eta_h_map (C : DGCat.{0}) {X Y : C.Obj} (x : X ⟶ Y) :
    C.eta.h.map x = x := by
  obtain ⟨x,rfl⟩ := C.π_surjective x
  rw [Obj.h_map_arm,eta_arm_single]

theorem eta_h (C : DGCat.{0}) : C.eta.h = 𝟭 C.Obj :=
  Functor.hext (fun _ => rfl) (fun _ _ x => heq_of_eq (C.eta_h_map x))

end DGCat

namespace Strict

theorem enh_h_map (F : Strict C D) {X Y : C.Obj} (x : X ⟶ Y) :
    F.enh.h.map x = F.h.map x := by
  obtain ⟨x,rfl⟩ := C.π_surjective x
  rw [DGCat.Obj.h_map_π,h_map_π]
  exact congrArg D.π (Subtype.ext (F.enh_first x.1))

theorem enh_h (F : Strict C D) : F.enh.h = F.h :=
  Functor.hext (fun _ => rfl) (fun _ _ x => heq_of_eq (F.enh_h_map x))

end Strict
end OAI.NumberTheory.Langlands.DG
