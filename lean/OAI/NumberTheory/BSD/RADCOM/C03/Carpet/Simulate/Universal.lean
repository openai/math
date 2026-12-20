module
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Simulate.API
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.Universal
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.WireUnique
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.StrictBuilder
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Total
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Functors

/-!
# Universality as tensor display
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Carpet

open Builder Sheet Arr Ob
variable {S : Studio}

theorem universal (P : Carpet S) : P.Universal := by
  intro C D _ _ _ _ _ _ F G h r s
  obtain ⟨H,_,_,i⟩ := h.universal G
  have mul {A B X Y} (f : S.Hom A B) (g : S.Hom X Y) :
      H.arr (F.arr f * F.arr g) = H.arr (F.arr f) * H.arr (F.arr g) := by
    rw [← r.arr_tensor, i.arr, i.arr, i.arr, s.arr_tensor]
  have cut {X Y : C.Ob} {U V} (hu : U ≤ X.full) (hv : V ≤ Y.full) :
      H.cut (U * V) = H.cut U * H.cut V := by
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    obtain ⟨B,rfl⟩ := h.obj_bij.2 Y
    obtain ⟨u,rfl⟩ := h.cut_surj hu
    obtain ⟨v,rfl⟩ := h.cut_surj hv
    rw [← r.cut_box, i.cut, i.cut, i.cut, s.cut_box]
  have L (X : C.Ob) (a : C.Arr) :
      H.arr (X.id * a) = (H.ob X).id * H.arr a := by
    refine h.wires.arr_eq (H.comp X.tensorLeft) ((H.ob X).tensorLeft.comp H) ?_ ?_ a
    · rintro _ ⟨A,B,f,rfl⟩
      change H.arr (X.id * F.arr f) = (H.ob X).id * H.arr (F.arr f)
      obtain ⟨T,rfl⟩ := h.obj_bij.2 X
      rw [← H.arr_idT, ← F.arr_id, mul]
    · intro Y U hu
      rw [Map.comp_cut, Map.comp_cut, tensorLeft_cut, tensorLeft_cut,
        cut le_rfl hu, H.cut_fullT]
  have R (a : C.Arr) (X : C.Ob) :
      H.arr (a * X.id) = H.arr a * (H.ob X).id := by
    refine h.wires.arr_eq (H.comp X.tensorRight) ((H.ob X).tensorRight.comp H) ?_ ?_ a
    · rintro _ ⟨A,B,f,rfl⟩
      change H.arr (F.arr f * X.id) = H.arr (F.arr f) * (H.ob X).id
      obtain ⟨T,rfl⟩ := h.obj_bij.2 X
      rw [← H.arr_idT, ← F.arr_id, mul]
    · intro Y U hu
      rw [Map.comp_cut, Map.comp_cut, tensorRight_cut, tensorRight_cut,
        cut hu le_rfl, H.cut_fullT]
  have t : H.StrictData := by
    apply H.strictData
    · rw [← r.obj_one, i.ob, s.obj_one]
    · intro a b
      rw [mul_eq_comp a b, mul_eq_comp (H.arr a) (H.arr b), H.arr_compT,
        R, L, H.src_arr, H.tgt_arr]
      simp
    · intro X Y
      obtain ⟨A,rfl⟩ := h.obj_bij.2 X
      obtain ⟨B,rfl⟩ := h.obj_bij.2 Y
      rw [← r.arr_braid, i.arr, i.ob, i.ob, s.arr_braid]
  let := t.sym
  refine ⟨H,inferInstance,t.sym,inferInstance,t.strictMul,⟨?_⟩,i⟩
  intro X Y d e U V hu hv
  have split : H.split X Y = (H.ob X * H.ob Y).id := t.split_eq d e
  rw [split, cut hu hv, map_id]
  exact inf_eq_left.mpr (Cut.mul_le_full (H.cut_le_full d hu) (H.cut_le_full e hv))

end OAI.NumberTheory.BSD.RADCOM.Carpet
