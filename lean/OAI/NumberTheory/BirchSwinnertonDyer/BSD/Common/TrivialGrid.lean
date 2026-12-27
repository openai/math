module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FrameGrid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineTensor

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

namespace FrameGrid

variable {R S : Type} [CommRing R] [CommRing S]
  {A B A' B' : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup A'] [AddCommGroup B']

namespace Triv

@[ext] structure E (R : Type) [CommRing R] (A B : Type) where
  x : A
  y : B
  z : Rˣ

instance : SMul Rˣ (E R A B) := ⟨fun r e => ⟨e.x, e.y, r * e.z⟩⟩

instance : MulAction Rˣ (E R A B) where
  one_smul _ := E.ext rfl rfl (one_mul _)
  mul_smul _ _ _ := E.ext rfl rfl (mul_assoc ..)

def horiz : Side (@E.y R _ A B) E.x where
  add e f := ⟨e.x + f.x, e.y, e.z * f.z⟩
  zero b := ⟨0,b,1⟩
  neg e := ⟨-e.x,e.y,e.z⁻¹⟩
  idx_add _ := rfl
  idx_neg _ := rfl
  idx_zero _ := rfl
  proj_add _ := rfl
  assoc _ _ := E.ext (add_assoc ..) rfl (mul_assoc ..)
  comm h := E.ext (add_comm ..) h (mul_comm ..)
  add_zero _ := E.ext (add_zero _) rfl (mul_one _)
  add_neg _ := E.ext (add_neg_cancel _) rfl (mul_inv_cancel _)

def vert : Side (@E.x R _ A B) E.y where
  add e f := ⟨e.x, e.y + f.y, e.z * f.z⟩
  zero a := ⟨a,0,1⟩
  neg e := ⟨e.x,-e.y,e.z⁻¹⟩
  idx_add _ := rfl
  idx_neg _ := rfl
  idx_zero _ := rfl
  proj_add _ := rfl
  assoc _ _ := E.ext rfl (add_assoc ..) (mul_assoc ..)
  comm h := E.ext h (add_comm ..) (mul_comm ..)
  add_zero _ := E.ext rfl (add_zero _) (mul_one _)
  add_neg _ := E.ext rfl (add_neg_cancel _) (mul_inv_cancel _)

end Triv

@[instance_reducible]
def trivial (R : Type) [CommRing R] (A B : Type) [AddCommGroup A] [AddCommGroup B] :
    FrameGrid R A B where
  E := Triv.E R A B
  fst := Triv.E.x
  snd := Triv.E.y
  h := Triv.horiz
  v := Triv.vert
  interchange _ _ _ _ := Triv.E.ext rfl rfl (mul_mul_mul_comm ..)
  fst_smul _ _ := rfl
  snd_smul _ _ := rfl
  torsor {e f} h h' := by
    refine ⟨e.z / f.z, Triv.E.ext h.symm h'.symm (div_mul_cancel ..), ?_⟩
    exact fun r hr => (eq_div_iff_mul_eq' ..).mpr (congrArg Triv.E.z hr)
  smul_h _ _ _ _ := Triv.E.ext rfl rfl (mul_assoc ..).symm
  smul_v _ _ _ _ := Triv.E.ext rfl rfl (mul_assoc ..).symm

end FrameGrid

namespace LineMod.Frame

def oneEquiv (R : Type) [CommRing R] : Rˣ ≃ Frame (1 : LineMod R) where
  toFun z := z • o
  invFun x := x.ratio o
  left_inv _ := ((eq_ratio_iff ..).mpr rfl).symm
  right_inv _ := ratio_smul ..

@[simp] theorem val_oneEquiv {R : Type} [CommRing R] (r : Rˣ) :
    (oneEquiv R r).val = (r : R) := mul_one _

end LineMod.Frame
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
