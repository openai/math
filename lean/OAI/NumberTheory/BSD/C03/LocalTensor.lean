module

public import OAI.NumberTheory.BSD.C03.LocalStage
public import OAI.NumberTheory.BSD.C03.Place.Tensor
public import OAI.NumberTheory.BSD.Cat.SliceTensor
import OAI.NumberTheory.BSD.C03.TensorMaps
import OAI.NumberTheory.BSD.C03.Place.Extension

/-!
# The tensor stage K at a fixed duration

Reduction functor `redK` to `K` is monoidal, for a monoidal place.
Its tensorator forgets to `redTens`. We translate cylinder rules.
We also express shifts as tensoring by the shifted unit.
No positivity or completeness needed.
-/

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Function

namespace OAI.NumberTheory.BSD.AC
variable {A : AC} [A.Tensor]

@[expose] public section
namespace BarePlace
variable (v : A.BarePlace) [v.IsMonoidal]

@[implicit_reducible] def reductionK (t : ℝ) : (v.ordK t).Reduction where
  F := v.red t
  proj := v.proj t
  comp_proj := v.red_map_comp_proj t
  surj := v.proj_surjective t
  tens := v.redTens t
  tens_proj := v.redTens_comp_proj t
  ok := v.killed_red t
  ok_tens h _ := Killed.tens h _
  bij_unit_left h := Killed.proj_tens h _
  bij_unit_right h := Killed.tens_proj h _

instance (t : ℝ) : (v.K t).Tensor := (v.reductionK t).tensor

instance (t : ℝ) : (v.redK t).Monoidal := (v.reductionK t).monoidal

theorem forget_tensIso (t : ℝ) (X Y : A.C.Obj) :
    (v.ordK t).forget.mapIso ((v.redK t).tensIso X Y) = v.redTens t X Y := rfl

theorem forget_tens {t : ℝ} (X Y : (v.K t).Obj) :
    (v.ordK t).forget.obj (X ⊗ₒ Y) =
      (v.ordK t).forget.obj X ⊗ₒ (v.ordK t).forget.obj Y := rfl

theorem forget_map_tens {t : ℝ} {X Y X' Y' : (v.K t).Obj}
    (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') :
    (v.ordK t).forget.map (f ⊗ₕ g) =
      (v.ordK t).forget.map f ⊗ₕ (v.ordK t).forget.map g := rfl

/-- The tensorator on bundles. -/
@[implicit_reducible] def tensK (t : ℝ) (B D : A.Bundle) :
    v.RK t (B ⊗ᵦ D) ≅ₒ v.RK t B ⊗ₒ v.RK t D :=
  (v.redK t).tensIso B.obj D.obj

theorem map_tensK_cyl (t : ℝ) (B D : A.Bundle) (X : (v.R t B).Cut) :
    (v.tensK t B D).hom.map (v.wrapRK t _ (v.cyl t B D X)) =
      (v.RK t D).tensRight.cut (v.wrapRK t B X) :=
  (v.ordK t).cut.injective (v.redTens_cyl t B D X)

theorem map_tensK_cyl' (t : ℝ) (B D : A.Bundle) (Y : (v.R t D).Cut) :
    (v.tensK t B D).hom.map (v.wrapRK t _ (v.cyl' t B D Y)) =
      (v.RK t B).tensLeft.cut (v.wrapRK t D Y) :=
  (v.ordK t).cut.injective (v.redTens_cyl' t B D Y)

end BarePlace

theorem Place.map_tensK_specK (v : A.Place) (t : ℝ) (B D : A.Bundle) (X : B.Cut) :
    (v.tensK t B D).hom.map (v.specK t (B ⊗ᵦ D) (D.fiber.tensRight.cut X)) =
      (v.RK t D).tensRight.cut (v.specK t B X) := by
  rw [← v.wrapRK_spec, v.spec_cyl]
  exact v.map_tensK_cyl t B D _

end

/-! ### Shifts and tensors -/

namespace BarePlace
variable (v : A.BarePlace) [v.IsMonoidal]

private def unitB (t : ℝ) (B : A.Bundle) :
    v.tw t B ≅ᵦ v.tw t A.unit ⊗ᵦ B :=
  (v.twIso t B.unitLeft.symm).trans (v.twTens t A.unit B)

private theorem inv_nat {C : Stage} [C.Tensor] {X Y : C.Obj} (f : X ⟶ₒ Y) :
    Y.unitLeft.symm.hom ∘ₒ f = C.unit.id ⊗ₕ f ∘ₒ X.unitLeft.symm.hom := by
  apply (Hom.cancel_left Y.unitLeft.bijective.1).mp
  rw [← Hom.assoc, Iso.hom_symm_comp, Hom.id_comp,
    ← Hom.assoc, unitLeft_nat, Hom.assoc, Iso.hom_symm_comp, Hom.comp_id]

private theorem unitB_nat (t : ℝ) {B D : A.Bundle} (f : B ⟶ᵦ D) :
    (v.unitB t D).obj.hom ∘ₒ (v.SH t).map f.obj =
      (v.tw t A.unit).obj.tensLeft.map f.obj ∘ₒ (v.unitB t B).obj.hom := by
  have : (v.unitB t D).hom ∘ᵦ v.twHom t f =
      ((v.tw t A.unit).id.tens f) ∘ᵦ (v.unitB t B).hom := by
    exact Bundle.Hom.ext_fiber (inv_nat f.fiber)
  exact congrArg Bundle.Hom.obj this

public section

/-- Shifting is tensoring with the shifted unit. -/
def shiftUnit (t : ℝ) :
    (v.SH t).NatIso (v.tw t A.unit).obj.tensLeft :=
  extendIso (fun B => (v.unitB t B).obj) (v.unitB_nat t)

theorem shiftUnit_gen (t : ℝ) (B : A.Bundle) :
    (v.tw t B).gen (v.tw t A.unit ⊗ᵦ B) ((v.shiftUnit t).app B.obj).hom =
      B.fiber.unitLeft.symm.hom := by
  rw [shiftUnit, extendIso_app (F := v.SH t) (G := (v.tw t A.unit).obj.tensLeft)
    (fun B => (v.unitB t B).obj) (v.unitB_nat t) B]
  exact (v.unitB t B).comm

@[expose] def shiftTens (t : ℝ) (X Y : A.C.Obj) :
    (v.SH t).obj (X ⊗ₒ Y) ≅ₒ (v.SH t).obj X ⊗ₒ Y :=
  ((v.shiftUnit t).app _).trans <|
    (Obj.assoc _ X Y).symm.trans (((v.shiftUnit t).app X).symm.tens (.refl Y))

end
end BarePlace
end OAI.NumberTheory.BSD.AC
