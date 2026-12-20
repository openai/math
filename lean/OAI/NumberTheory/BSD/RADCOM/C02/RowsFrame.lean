module
public import OAI.NumberTheory.BSD.RADCOM.C02.Rows
public import OAI.NumberTheory.HeckeWeil.G.Copies

/-! Frame of row labels. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rows

open OAI.NumberTheory.HeckeWeil.G

variable {ι : Type*}

abbrev copy (ι : Type*) (I : Slots) : Rows ι := const ι I

/-- Apply different gates on different slots. -/
def Gate.ctrl (I : Slots) {A B : Rows ι} (g : I → A.Gate B) :
    ((copy ι I).prod A).Gate ((copy ι I).prod B) :=
  fun i =>
    { toFun := fun (j, a) => (j, g j i a)
      invFun := fun (j, b) => (j, (g j i).symm b)
      left_inv := fun (j, a) => Prod.ext rfl ((g j i).symm_apply_apply a)
      right_inv := fun (j, b) => Prod.ext rfl ((g j i).apply_symm_apply b) }

@[instance_reducible] def frame (ι : Type 1) [Nonempty ι] : Frame where
  Reg := Rows ι
  box := prod
  unit := unit ι
  Gate := Gate
  Ω := ι
  L A i := ULift (A i)
  pack := (Equiv.ulift.prodCongr .ulift).trans (.symm .ulift)
  eval g i := Equiv.ulift.trans ((g i).trans (.symm .ulift))
  faithful h := by
    funext i
    exact Equiv.ext fun a => congrArg ULift.down (h i (.up a))
  id := .refl
  inv := .symm
  seq := .trans
  par := .prod
  swap := .swap
  assoc := .assoc
  unitor := .runit
  eval_id _ _ _ := rfl
  eval_inv _ _ := rfl
  eval_seq _ _ _ _ := rfl
  eval_par _ _ _ _ _ := rfl
  eval_swap _ _ _ _ _ := rfl
  eval_assoc _ _ _ _ _ _ _ := rfl
  eval_unitor _ _ _ _ := rfl

instance (ι : Type 1) [Nonempty ι] : Copies (frame ι) where
  copy := copy ι
  write _ _ := .symm .ulift
  perm _ _ e := fun _ => e
  fuse _ _ := fun _ => .refl _
  ctrl := Gate.ctrl
  eval_perm _ _ _ _ _ := rfl
  eval_fuse _ _ _ _ _ := rfl
  eval_ctrl _ _ _ _ _ _ _ := rfl

end OAI.NumberTheory.BSD.RADCOM.Rows
