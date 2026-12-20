module
public import OAI.NumberTheory.BSD.RADCOM.C03.Strict.Tensor
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TensorLift
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TensorReflect
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TensorComp

/-!
# Strictification: doing the tensor lift

Also the links `bridge` for adjusting the new generic-fiber functor.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.SF
open Sheet Sheet.Ob Sheet.Arr

namespace New

variable (W : Coh) [Std W]

section
attribute [local instance] monoid

instance : (D W).Tensor := (splits W).liftTensor
instance : (J W).Sym := (splits W).liftSym

end

instance : (D W).RightExact := (J W).reflect_rightExact
instance : (D W).Rectangle := (J W).liftRectangle

variable {W}

theorem J_unit : (J W).unit = Label.unit := rfl

variable (X Y : (D W).Ob)

theorem J_split : (J W).split X Y = Label.split (lab X) (lab Y) := rfl

theorem lab_mul : lab (X * Y) = lab X * lab Y := rfl
theorem lab_one : lab (1 : (D W).Ob) = 1 := rfl
theorem obj_mul (x y : Label W) : obj (x * y) = obj x * obj y := rfl


theorem roof_mul (nb : ¬W.Bundle ((J W).ob (X * Y))) :
    roof (X * Y) = roof X * roof Y := by
  rw [J_ob,lab_mul] at nb
  obtain ⟨e,s⟩ := Label.roof_mul _ _ nb
  have : obj (lab (X * Y)).top = obj (lab X).top * obj (lab Y).top := by
    rw [lab_mul,e,obj_mul]
  apply Map.Faithful.inj (F := J W) (by wt) (by wt) (by wt)
  apply ((J W).iso_split (X := X) (Y := Y) (by wt) (by wt)).mono.cancel (by wt) (by wt)
  rwₒ [← Map.split_nat_tgt,J_roof,J_roof,J_roof,J_split,J_split,src_roof,src_roof,
    lab_obj,lab_obj,lab_mul,s]

def bridge : (W.η.comp (J W)).Link where
  src := X
  tgt := (lab X).l.tgt
  dom := by wt
  iso := (lab X).l.iso
  iso_on := by wt
  isIso := by wt

@[wt] theorem bridge_src : (bridge X).src = X := rfl
@[wt] theorem bridge_tgt : (bridge X).tgt = (lab X).l.tgt := rfl
theorem bridge_iso : (bridge X).iso = (lab X).l.iso := rfl

theorem bridge_arr (f : (D W).Arr) :
    (bridge f.src).arr (bridge f.tgt) f = generic f := rfl


theorem bridge_one : bridge (1 : (D W).Ob) = 1 := by
  apply Map.Link.ext (by wt)
  rw [bridge_iso,lab_one,Map.Link.iso_one,Map.comp_unit,J_unit,← Map.Link.iso_one]
  exact Label.cmp_unit.iso_sq.symm

theorem bridge_mul : bridge (X * Y) = bridge X * bridge Y := by
  apply Map.Link.ext (by wt)
  rw [bridge_iso,lab_mul,Map.Link.iso_mul,bridge_iso,bridge_iso,bridge_src,bridge_src,
    Map.comp_split,J_ob,J_ob,J_split,← comp_assoc,← Map.Link.iso_mul]
  exact (Label.cmp_split ..).iso_sq.symm

end New
end OAI.NumberTheory.BSD.RADCOM.Coh.SF
