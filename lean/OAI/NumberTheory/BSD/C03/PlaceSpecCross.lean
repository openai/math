module

public import OAI.NumberTheory.BSD.C03.Place.Tensor
public import OAI.NumberTheory.BSD.Cat.Grid.CutDefs
import OAI.NumberTheory.BSD.C03.Place.Cylinder
import OAI.NumberTheory.BSD.C03.Place.Spec
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic

/-!
# Specialization of crosses

The rectangle specialization axiom also identifies specialization of
**sum** of the opposing cylinders, by additivity.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.AC.Place

variable {A : AC} [A.Tensor] (v : A.Place) (t : ℝ) (B D : A.Bundle)

private theorem sup_of_inf (X Y : B.Cut)
    (h : v.spec t B (X ⊓ Y) = v.spec t B X ⊓ v.spec t B Y) :
    v.spec t B (X ⊔ Y) = v.spec t B X ⊔ v.spec t B Y := by
  symm
  apply v.red_eq_of_dlen (sup_le (v.spec_mono t B le_sup_left) (v.spec_mono t B le_sup_right))
  apply add_right_cancel (b := A.dlen (v.spec t B (X ⊓ Y)))
  rw [h, A.dlen_mod, ← h, dlen_spec, dlen_spec, dlen_spec, dlen_spec, ← mul_add,
    ← mul_add, ← len_val, add_comm (len (X ⊓ Y))]

theorem spec_cross (X : B.Cut) (Y : D.Cut) :
    v.spec t (B ⊗ᵦ D) (X.cross Y) =
      v.cyl t B D (v.spec t B X) ⊔ v.cyl' t B D (v.spec t D Y) := by
  rw [Cut.cross, ← tensRight_cut, ← tensLeft_cut,
    v.sup_of_inf t _ _ _ (v.spec_rect ..), spec_cyl, spec_cyl']

theorem map_spec_cross (X : B.Cut) (Y : D.Cut) :
    (v.redTens t B.obj D.obj).hom.map (v.spec t (B ⊗ᵦ D) (X.cross Y)) =
      (v.spec t B X).cross (v.spec t D Y) := by
  rw [spec_cross, Hom.map_sup, BarePlace.redTens_cyl, BarePlace.redTens_cyl',
    tensRight_cut, tensLeft_cut]
  rfl

end OAI.NumberTheory.BSD.AC.Place
