module

public import OAI.NumberTheory.BSD.Central.Point.TensorMaps
public import OAI.NumberTheory.BSD.Central.Point.Flat
public import OAI.NumberTheory.BSD.Cat.Grid.CutDefs
import OAI.NumberTheory.BSD.Cat.Grid.CutFlat

/-!
# Boxes and crosses at a point
-/

public section

namespace OAI.NumberTheory.BSD.AC.Point

open ShaFiniteness Stage Obj HeckeWeil.AR

private theorem map_inf_aux {D : Stage} {X Y : D.Obj} (e : X ≅ₒ Y) (U V : X.Cut) :
    e.hom.map (U ⊓ V) = e.hom.map U ⊓ e.hom.map V := by
  rw [← Hom.map_inf_comap, Hom.comap_map_of_injective e.injective]

variable {A : AC} [A.Tensor] (P : A.Point)
variable (B C : A.Bundle)
variable (X : B.Cut) (Y : C.Cut)

theorem map_spec_cyl' :
    (P.tensIso B C).hom.map (P.spec (B ⊗ᵦ C) (B.fiber.tensLeft.cut Y)) =
      (P.obj B).tensLeft.cut (P.spec C Y) := by
  have h : (C.braid B).fiber.hom.map (B.fiber.tensRight.cut Y) = B.fiber.tensLeft.cut Y := by
    rw [tensLeft_cut, tensRight_cut]
    exact map_braid_tens ..
  rw [← h, ← P.mapIso_map_spec, P.mapIso_hom, (P.tensIso_braid C B).w_map, P.map_spec_cyl,
    tensRight_cut, map_braid_tens, tensLeft_cut]

theorem spec_cyl' :
    P.spec (B ⊗ᵦ C) (B.fiber.tensLeft.cut Y) = P.cyl' B C (P.spec C Y) := by
  rw [cyl', ← P.map_spec_cyl',
    Hom.comap_map_of_injective (P.tensIso B C).injective]

theorem len_spec_tens {T : P.D.Obj} (V : T.Cut) :
    len (P.spec B X ⊗ₛ V) = len X * len V := by
  rw [Cut.tens_eq_map_left, Hom.len_map_of_injective (P.short_tens B X T).injective,
    ← tensLeft_cut, (P.maskVol_sub B X).left.len_cut, Cut.vol_sub, len_spec]

theorem len_tens_spec {T : P.D.Obj} (U : T.Cut) :
    len (U ⊗ₛ P.spec C Y) = len U * len Y := by
  rw [Cut.tens_eq_map_right, Hom.len_map_of_injective (P.short_tens' C Y T).injective,
    ← tensRight_cut, (P.maskVol_sub C Y).right.len_cut, Cut.vol_sub, len_spec, mul_comm]

theorem rigid_cyl :
    P.Rigid (B ⊗ᵦ C) (C.fiber.tensRight.cut X) (B.fiber.tensLeft.cut Y) := by
  apply (P.rigid_iff_inf ..).mpr
  symm
  apply eq_of_len_eq (P.spec_inf_le ..)
  rw [len_spec,
    ← Hom.len_map_of_injective (P.tensIso B C).injective,
    map_inf_aux, map_spec_cyl, map_spec_cyl']
  rw [tensLeft_cut, tensRight_cut, ← Cut.tens_eq_inf, Cut.len_tens,
    tensLeft_cut, tensRight_cut, ← Cut.tens_eq_inf_of_flat_left _ _ (P.flat_quot B X),
    P.len_spec_tens, P.len_spec]

theorem spec_tens :
    P.spec (B ⊗ᵦ C) (X ⊗ₛ Y) =
      P.cyl B C (P.spec B X) ⊓ P.cyl' B C (P.spec C Y) := by
  rw [Cut.tens_eq_inf, ← tensRight_cut, ← tensLeft_cut,
    (P.rigid_cyl B C X Y).spec_inf, spec_cyl, spec_cyl']

theorem spec_cross :
    P.spec (B ⊗ᵦ C) (Cut.cross X Y) =
      P.cyl B C (P.spec B X) ⊔ P.cyl' B C (P.spec C Y) := by
  rw [Cut.cross, ← tensRight_cut, ← tensLeft_cut,
    (P.rigid_cyl B C X Y).spec_sup, spec_cyl, spec_cyl']

theorem map_spec_tens :
    (P.tensIso B C).hom.map (P.spec (B ⊗ᵦ C) (X ⊗ₛ Y)) =
      P.spec B X ⊗ₛ P.spec C Y := by
  rw [spec_tens, map_inf_aux,
    map_cyl, map_cyl', tensRight_cut, tensLeft_cut,
    ← Cut.tens_eq_inf_of_flat_left _ _ (P.flat_quot B X)]

theorem map_spec_cross :
    (P.tensIso B C).hom.map (P.spec (B ⊗ᵦ C) (Cut.cross X Y)) =
      (P.spec B X).cross (P.spec C Y) := by
  rw [spec_cross, Hom.map_sup, map_cyl, map_cyl', tensRight_cut, tensLeft_cut, Cut.cross]

end OAI.NumberTheory.BSD.AC.Point
