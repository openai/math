module

public import OAI.NumberTheory.Langlands.DG.Cat
public import OAI.NumberTheory.Langlands.DG.Grading

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


namespace DGCat

/-- Twist datum. -/
structure Twist (C : DGCat) where
  obj : C.Obj
  tau : C.hom obj obj
  deg : Deg 1 tau
  eqn : (C.hom _ _).d tau + C.comp tau tau = 0

variable {C : DGCat}

def twistD (X Y : C.Twist) : Module.End ℚ (C.hom X.obj Y.obj) :=
  (C.hom _ _).d + C.comp Y.tau -
    (C.comp.flip X.tau ∘ₗ (C.hom _ _).signs 1)

theorem twistD_apply (X Y : C.Twist) {m} {f : C.hom X.obj Y.obj} (hf : Deg m f) :
    twistD X Y f = (C.hom _ _).d f + C.comp Y.tau f - sign m • C.comp f X.tau := by
  rw [twistD,LinearMap.sub_apply,LinearMap.comp_apply,Gr.signs_apply _ hf,one_mul,map_smul]
  rfl

theorem twistD_deg (X Y : C.Twist) {m} {f : C.hom X.obj Y.obj} (hf : Deg m f) :
    Deg (m+1) (twistD X Y f) := by
  rw [twistD_apply _ _ hf]
  exact (hf.d.add (by rw [add_comm]; exact C.comp_deg Y.deg hf)).sub
    ((C.comp_deg hf X.deg).smul _)

abbrev twistHom (X Y : C.Twist) : Ch where
  toGr := (C.hom X.obj Y.obj).toGr
  d := twistD X Y
  d_deg := twistD_deg X Y
  dd f := by
    induction f using Gr.induction with
    | pure m f hf =>
      rw [twistD_apply X Y (twistD_deg X Y hf),twistD_apply X Y hf]
      rw [map_sub,map_add,map_smul,Ch.dd,C.d_comp _ hf,C.d_comp _ Y.deg,
        show (C.hom _ _).d X.tau = -C.comp _ _ from eq_neg_of_add_eq_zero_left X.eqn,
        show (C.hom _ _).d Y.tau = -C.comp _ _ from eq_neg_of_add_eq_zero_left Y.eqn]
      simp [sign_add,C.assoc,smul_sub,smul_add,smul_smul]
      abel
    | add _ _ h k => rw [map_add,map_add,h,k,add_zero]

def twist (C : DGCat) : DGCat where
  Obj := C.Twist
  hom := twistHom
  id X := C.id X.obj
  comp := C.comp
  id_deg _ := C.id_deg _
  d_id X := by
    change twistD X X (C.id X.obj) = _
    rw [twistD_apply _ _ (C.id_deg _)]
    simp
  comp_deg := C.comp_deg
  id_comp := C.id_comp
  comp_id := C.comp_id
  assoc := C.assoc
  d_comp {X Y Z j g} f hg := by
    change twistD X Z (C.comp g f) = C.comp (twistD Y Z g) f + sign j • C.comp g (twistD X Y f)
    induction f using Gr.induction with
    | pure m f hf =>
      rw [twistD_apply _ _ (C.comp_deg hg hf),twistD_apply _ _ hg,twistD_apply _ _ hf,C.d_comp _ hg]
      simp [sign_add,C.assoc,smul_sub,smul_add,smul_smul]
      abel
    | add _ _ h k =>
      rw [map_add,map_add,h,k,map_add,map_add,map_add,smul_add]
      abel

end DGCat
end OAI.NumberTheory.Langlands.DG
