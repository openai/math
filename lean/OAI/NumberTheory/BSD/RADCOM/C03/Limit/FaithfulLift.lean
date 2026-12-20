module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Sym
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalReflection
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Exact

/-!
# Lifting a symmetric tensor functor through a faithful strict one
-/

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map
noncomputable section
variable {C D E : Sheet} [C.Tensor] [D.Tensor] [E.Tensor]
variable (F : C.Map E) (J : D.Map E)
variable [F.Sym]

/-- Data to lift strictly through J. -/
public structure FaithfulLiftData where
  ob : C.Ob → D.Ob
  image (X) : J.ob (ob X) = F.ob X
  arr (f : C.Arr) : ∃ a, (a :ₒ ob f.src ⟶ ob f.tgt) ∧ J.arr a = F.arr f
  unit : ∃ a, (a :ₒ ob 1 ⟶ 1) ∧ J.arr a = F.unit
  split (X Y) : ∃ a, (a :ₒ ob (X * Y) ⟶ ob X * ob Y) ∧ J.arr a = F.split X Y

namespace FaithfulLiftData

variable {F J} (s : F.FaithfulLiftData J)

def a (f : C.Arr) := (s.arr f).choose

@[local wt] theorem a_src (f : C.Arr) : (s.a f).src = s.ob f.src :=
  (s.arr f).choose_spec.1.src
@[local wt] theorem a_tgt (f : C.Arr) : (s.a f).tgt = s.ob f.tgt :=
  (s.arr f).choose_spec.1.tgt
theorem a_image (f : C.Arr) : J.arr (s.a f) = F.arr f :=
  (s.arr f).choose_spec.2

def u := s.unit.choose
def sp (X Y) := (s.split X Y).choose

@[local wt] theorem u_src : s.u.src = s.ob 1 := s.unit.choose_spec.1.src
@[local wt] theorem u_tgt : s.u.tgt = 1 := s.unit.choose_spec.1.tgt
theorem u_image : J.arr s.u = F.unit := s.unit.choose_spec.2

@[local wt] theorem sp_src (X Y) : (s.sp X Y).src = s.ob (X * Y) :=
  (s.split X Y).choose_spec.1.src
@[local wt] theorem sp_tgt (X Y) : (s.sp X Y).tgt = s.ob X * s.ob Y :=
  (s.split X Y).choose_spec.1.tgt
theorem sp_image (X Y) : J.arr (s.sp X Y) = F.split X Y :=
  (s.split X Y).choose_spec.2

variable [F.Total] [J.Total] [J.PP] [J.Reflects]

public def lift : C.Map D where
  Dom _ := True
  dom_zero := trivial
  dom_plus _ _ := trivial
  dom_iso _ _ := trivial
  ob := s.ob
  arr := s.a
  src_arr := s.a_src
  tgt_arr := s.a_tgt
  arr_id' X _ := by
    rwₒ [← J.arr_injT, a_image, arr_idT, arr_idT, image]
  arr_add' f g h _ _ := by
    rwₒ [← J.arr_injT, a_image, J.arr_addT, a_image, a_image, F.arr_addT]
  arr_comp' g f h _ _ _ := by
    rwₒ [← J.arr_injT, a_image, J.arr_compT, a_image, a_image, F.arr_compT]

public instance : s.lift.Total := ⟨fun _ => trivial⟩

public theorem lift_ob (X) : s.lift.ob X = s.ob X := by rfl

public theorem image_ob (X) : J.ob (s.lift.ob X) = F.ob X := s.image X
public theorem image_arr (f) : J.arr (s.lift.arr f) = F.arr f := s.a_image f

private theorem mid [F.PP] : s.lift.MidExact where
  mid h _ _ _ := by
    have := h.mid
    rwₒ [← J.exact_arr_iffT, image_arr, image_arr]
    exact F.exact_arrT h

@[no_expose] public instance [F.PP] [C.Reg] : s.lift.PP :=
  let := s.mid
  s.lift.canonicalPP

attribute [local wt] lift_ob

variable [J.Sym] [J.StrictMul]

@[no_expose] public instance : s.lift.Sym where
  dom_one := trivial
  dom_mul _ _ := trivial
  unit := s.u
  split := s.sp
  unit_on := s.unit.choose_spec.1
  split_on X Y := (s.split X Y).choose_spec.1
  unit_iso := by rw [← J.iso_arr_iffT, u_image]; exact F.iso_unit
  split_iso X Y _ _ := by rw [← J.iso_arr_iffT, sp_image]; wt
  split_one_mul X _ := by
    rwₒ [lift_ob, ← J.arr_injT, J.arr_compT, J.arr_mulT, J.arr_idT, u_image,
      sp_image, image, F.split_one_mulT]
  split_mul_one X _ := by
    rwₒ [lift_ob, ← J.arr_injT, J.arr_compT, J.arr_mulT, J.arr_idT, u_image,
      sp_image, image, F.split_mul_oneT]
  split_assoc X Y Z _ _ _ := by
    rwₒ [lift_ob, lift_ob, ← J.arr_injT, J.arr_compT, J.arr_compT,
      J.arr_mulT, J.arr_mulT, J.arr_idT, J.arr_idT, image, image,
      sp_image, sp_image, sp_image, sp_image, F.split_assocT]
  natural f g _ _ _ _ := by
    rwₒ [← J.arr_injT, J.arr_compT, J.arr_compT, J.arr_mulT,
      image_arr, image_arr, sp_image, sp_image, image_arr, F.split_natT]
  swap X Y _ _ := by
    rwₒ [lift_ob, lift_ob, ← J.arr_injT, J.arr_compT, J.arr_compT,
      J.arr_swapT, image, image, sp_image, sp_image, image_arr, F.split_swapT]

public theorem image_unit : J.arr s.lift.unit = F.unit := s.u_image

public theorem image_split (X Y) : J.arr (s.lift.split X Y) = F.split X Y :=
  s.sp_image X Y

end FaithfulLiftData
end
end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
