module

public import OAI.NumberTheory.BSD.C14.Dual.Tensor
import OAI.NumberTheory.BSD.Cat.Grid.CutFlat
import OAI.NumberTheory.BSD.Cat.ScaleDefs

/-!
# Dual binary boxes in flat tensor categories

Also length/gap formulas in volume-respecting categories.
-/

public section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj

open HeckeWeil.AR OrderDual
open scoped HeckeWeil.AR.DualLen

variable {C : Stage} [C.Tensor] {X X' Y Y' : C.Obj}

namespace DCut

section volume
variable [C.TensorVol] (U U' : X.DCut) (V V' : Y.DCut)

theorem len_cross :
    len (U.cross V) = len U * Y.vol + X.vol * len V - len U * len V := by
  simp only [len_def, ofDual_cross, Cut.len_tens, TensorVol.vol_tens]
  ring

@[simp] theorem gap_tens_cross :
    gap (U ⊗ᵈ V) (U'.cross V') = gap U U' * gap V V' := by
  simp only [gap_def, ofDual_cross, ofDual_tens, Cut.gap_tens_cross]

theorem gap_tens_left :
    gap (U ⊗ᵈ V) (U' ⊗ᵈ V) = gap U U' * len V := by
  simp only [gap_def, ofDual_tens, Cut.gap_cross_left, len_def]

theorem gap_tens_right :
    gap (U ⊗ᵈ V) (U ⊗ᵈ V') = len U * gap V V' := by
  simp only [gap_def, ofDual_tens, Cut.gap_cross_right, len_def]

end volume

/-! ## One-sided flatness -/

variable (U U' : X.DCut) (V V' : Y.DCut)

theorem sup_tens_of_flat (hV : (ofDual V).quot.Flat) :
    (U ⊔ U') ⊗ᵈ V = U ⊗ᵈ V ⊔ U' ⊗ᵈ V :=
  congrArg toDual (Cut.inf_cross_of_flat (ofDual U) (ofDual U') (ofDual V) hV)

theorem tens_sup_of_flat (hU : (ofDual U).quot.Flat) :
    U ⊗ᵈ (V ⊔ V') = U ⊗ᵈ V ⊔ U ⊗ᵈ V' :=
  congrArg toDual (Cut.cross_inf_of_flat (ofDual U) (ofDual V) (ofDual V') hU)

theorem cross_eq_sup_of_flat_left (hU : (ofDual U).quot.Flat) :
    U.cross V = U ⊗ᵈ ⊤ ⊔ ⊤ ⊗ᵈ V := by
  rw [← cross_bot, ← bot_cross]
  exact congrArg toDual (Cut.tens_eq_inf_of_flat_left (ofDual U) (ofDual V) hU)

theorem cross_eq_sup_of_flat_right (hV : (ofDual V).quot.Flat) :
    U.cross V = U ⊗ᵈ ⊤ ⊔ ⊤ ⊗ᵈ V := by
  rw [← cross_bot, ← bot_cross]
  exact congrArg toDual (Cut.tens_eq_inf_of_flat_right (ofDual U) (ofDual V) hV)

end DCut

namespace Hom

theorem dmap_tens_id_tens_of_flat (g : Y ⟶ₒ Y') (U : X.DCut) (V : Y'.DCut)
    (hU : (ofDual U).quot.Flat) :
    (X.id ⊗ₕ g).dmap (U ⊗ᵈ V) = U ⊗ᵈ g.dmap V :=
  congrArg toDual (comap_cross_id_tens_of_flat g (ofDual U) (ofDual V) hU)

theorem dmap_tens_tens_id_of_flat (f : X ⟶ₒ X') (U : X'.DCut) (V : Y.DCut)
    (hV : (ofDual V).quot.Flat) :
    (f ⊗ₕ Y.id).dmap (U ⊗ᵈ V) = f.dmap U ⊗ᵈ V :=
  congrArg toDual (comap_cross_tens_id_of_flat f (ofDual U) (ofDual V) hV)

theorem dmap_tens_of_flat (f : X ⟶ₒ X') (g : Y ⟶ₒ Y')
    (U : X'.DCut) (V : Y'.DCut)
    (hU : (ofDual U).quot.Flat) (hV : (ofDual (g.dmap V)).quot.Flat) :
    (f ⊗ₕ g).dmap (U ⊗ᵈ V) = f.dmap U ⊗ᵈ g.dmap V :=
  congrArg toDual (comap_cross_of_flat f g (ofDual U) (ofDual V) hU hV)

end Hom

/-! ## Flat tensor categories -/

section flat
variable [C.TensorFlat]

namespace DCut
variable (U U' : X.DCut) (V V' : Y.DCut)

theorem sup_tens :
    (U ⊔ U') ⊗ᵈ V = U ⊗ᵈ V ⊔ U' ⊗ᵈ V :=
  sup_tens_of_flat _ _ _ (flat _)

theorem tens_sup :
    U ⊗ᵈ (V ⊔ V') = U ⊗ᵈ V ⊔ U ⊗ᵈ V' :=
  tens_sup_of_flat _ _ _ (flat _)

theorem finset_sup_tens {α : Type*} (s : Finset α) (u : α → X.DCut) (v : Y.DCut) :
    s.sup u ⊗ᵈ v = s.sup (fun i => u i ⊗ᵈ v) := by
  classical
  induction s using Finset.induction_on <;> simp [sup_tens, *]

theorem tens_finset_sup {α : Type*} (u : X.DCut) (s : Finset α) (v : α → Y.DCut) :
    u ⊗ᵈ s.sup v = s.sup (fun i => u ⊗ᵈ v i) := by
  classical
  induction s using Finset.induction_on <;> simp [tens_sup, *]

theorem cross_eq_sup :
    U.cross V = U ⊗ᵈ ⊤ ⊔ ⊤ ⊗ᵈ V :=
  cross_eq_sup_of_flat_left _ _ (flat _)

theorem cross_sup_sup :
    (U ⊔ U').cross (V ⊔ V') = U.cross V ⊔ U'.cross V' :=
  congrArg toDual (Cut.tens_inf_inf (ofDual U) (ofDual U') (ofDual V) (ofDual V'))

theorem tens_inf_cross :
    U ⊗ᵈ V ⊓ U'.cross V' = (U ⊓ U') ⊗ᵈ V ⊔ U ⊗ᵈ (V ⊓ V') :=
  congrArg toDual (Cut.cross_sup_tens (ofDual U) (ofDual U') (ofDual V) (ofDual V'))

theorem cross_sup_tens :
    U.cross V ⊔ U' ⊗ᵈ V' = (U ⊔ U').cross V ⊓ U.cross (V ⊔ V') :=
  congrArg toDual (Cut.tens_inf_cross (ofDual U) (ofDual U') (ofDual V) (ofDual V'))

end DCut

namespace Hom
variable (f : X ⟶ₒ X') (g : Y ⟶ₒ Y')

theorem dmap_tens (U : X'.DCut) (V : Y'.DCut) :
    (f ⊗ₕ g).dmap (U ⊗ᵈ V) = f.dmap U ⊗ᵈ g.dmap V :=
  dmap_tens_of_flat _ _ _ _ (flat _) (flat _)

@[simp] theorem drange_tens :
    (f ⊗ₕ g).drange = f.drange ⊗ᵈ g.drange :=
  congrArg toDual (ker_tens f g)

theorem dcomap_tens (U : X.DCut) (V : Y.DCut) :
    (f ⊗ₕ g).dcomap (U ⊗ᵈ V) =
      f.dker.cross g.dker ⊔ f.dcomap U ⊗ᵈ g.dcomap V :=
  congrArg toDual (map_cross f g (ofDual U) (ofDual V))

theorem dmap_cross (U : X'.DCut) (V : Y'.DCut) :
    (f ⊗ₕ g).dmap (U.cross V) =
      f.drange ⊗ᵈ g.drange ⊓ (f.dmap U).cross (g.dmap V) :=
  congrArg toDual (comap_tens f g (ofDual U) (ofDual V))

end Hom

end flat

theorem drect_cross [C.Strict] [C.TensorVol] (U : X.DCut) (V : Y.DCut) :
    (X.drect Y).cross U V = U.cross V := by
  let := tensorFlat_of_vol (C := C)
  exact (DCut.cross_eq_sup _ _).symm

end OAI.NumberTheory.ShaFiniteness.Stage.Obj
