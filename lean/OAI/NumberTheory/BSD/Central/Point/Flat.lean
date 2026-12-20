module

public import OAI.NumberTheory.BSD.Central.Point.Tensor
public import OAI.NumberTheory.BSD.Cat.MaskVol
import OAI.NumberTheory.BSD.Cat.TensorBasic

/-!
# Bundle and specialized-cut flatness
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AC.Point

open ShaFiniteness Stage Obj Function HeckeWeil.AR

variable {A : AC} [A.Tensor] (P : A.Point)
variable (B C : A.Bundle)

theorem vol_unit : P.D.unit.vol = 1 := by
  rw [← P.unitIso.vol_eq, P.vol_obj, Bundle.rank_unit]

theorem maskVol_obj : (P.obj B).MaskVol := P.vol_obj_tens B

theorem flat_obj : (P.obj B).Flat := (P.maskVol_obj B).flat

instance : (P.obj B).tensLeft.Exact := P.flat_obj B
instance : (P.obj B).tensRight.Exact := (P.flat_obj B).rightExact

theorem maskVol_link {x : P.D.Obj} (l : P.F.Link B.obj x) : x.MaskVol :=
  (P.maskVol_obj B).iso ((P.link B).change l)

theorem maskVol_tf {X : A.C.Obj} (h : TF X) : (P.F.obj X).MaskVol :=
  P.maskVol_link (Bundle.mkObj A X h) (P.F.root X)

theorem len_cyl (U : (P.obj B).Cut) :
    len (P.cyl B C U) = len U * C.rank := by
  rw [← Hom.len_map_of_injective (P.tensIso B C).injective, P.map_cyl,
    (P.maskVol_obj C).right.len_cut, P.vol_obj, mul_comm]

theorem len_cyl' (V : (P.obj C).Cut) :
    len (P.cyl' B C V) = B.rank * len V := by
  rw [← Hom.len_map_of_injective (P.tensIso B C).injective, P.map_cyl',
    (P.maskVol_obj B).left.len_cut, P.vol_obj]

theorem tensHom_injective {B B' C C' : A.Bundle}
    {f : P.obj B ⟶ₒ P.obj B'} {g : P.obj C ⟶ₒ P.obj C'}
    (hf : Injective f) (hg : Injective g) : Injective (P.tensHom f g) :=
  (P.tensIso ..).symm.injective.comp
    ((Hom.tens_injective_fg hf hg (P.flat_obj _) (P.flat_obj _)).comp (P.tensIso ..).injective)

variable (U : B.Cut)

theorem maskVol_sub : (P.spec B U).sub.MaskVol := P.vol_sub_tens B U

theorem maskVol_quot : (P.spec B U).quot.MaskVol := P.vol_quot_tens B U

theorem flat_sub : (P.spec B U).sub.Flat := (P.maskVol_sub B U).flat

theorem flat_quot : (P.spec B U).quot.Flat := (P.maskVol_quot B U).flat

theorem short_tens (Y : P.D.Obj) :
    ((P.spec B U).incl ⊗ₕ Y.id).Short ((P.spec B U).proj ⊗ₕ Y.id) :=
  (P.spec B U).short.tens_id_mask
    (P.maskVol_sub B U) (P.maskVol_obj B) (P.maskVol_quot B U) Y

theorem short_tens' (Y : P.D.Obj) :
    (Y.id ⊗ₕ (P.spec B U).incl).Short (Y.id ⊗ₕ (P.spec B U).proj) :=
  (P.spec B U).short.id_tens_mask
    (P.maskVol_sub B U) (P.maskVol_obj B) (P.maskVol_quot B U) Y

end OAI.NumberTheory.BSD.AC.Point
