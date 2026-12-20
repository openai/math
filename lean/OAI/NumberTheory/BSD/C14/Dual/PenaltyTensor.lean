module

public import OAI.NumberTheory.BSD.C14.Dual.Penalty
public import OAI.NumberTheory.BSD.C14.Box.PlaceDefs
public import OAI.NumberTheory.BSD.C03.Form.Tensor
public import OAI.NumberTheory.BSD.C03.Form.Maps
import OAI.NumberTheory.BSD.C14.Box.Place
import OAI.NumberTheory.BSD.C03.Form.LatTensor
import OAI.NumberTheory.BSD.C03.Place.Line
import OAI.NumberTheory.BSD.C03.Form.TensorMaps

/-!
# Compatibility of leakage penalty with tensoring

A penalty target cylindrical in one factor amounts to penalizing that
factor alone.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AC.BarePlace
open ShaFiniteness Stage Obj OrderDual

variable {A : AC} [A.Tensor] (v : A.BarePlace) [v.IsMonoidal] (t : ℝ) (B D : A.Bundle)

variable (X : (v.RL t B).DCut) (Y : (v.RL t D).DCut)

theorem penaltyForm_dbox_left :
    v.penaltyForm t (B ⊗ᵦ D) (v.dbox t B D X ⊤) = (v.penaltyForm t B X).tens D.form := by
  obtain ⟨U, rfl⟩ := (v.dwrapR t B).surjective X
  rw [dbox_top_right_wrap, penaltyForm, ofDual_dwrapR, ofDual_toDual,
    OrderIso.symm_apply_apply, embed_cyl, Lat.form_tens, Lat.form_zero, v.shift_tens,
    penaltyForm, ofDual_dwrapR, OrderIso.symm_apply_apply]

theorem penaltyForm_dbox_right :
    v.penaltyForm t (B ⊗ᵦ D) (v.dbox t B D ⊤ Y) = B.form.tens (v.penaltyForm t D Y) := by
  obtain ⟨U, rfl⟩ := (v.dwrapR t D).surjective Y
  rw [dbox_top_left_wrap, penaltyForm, ofDual_dwrapR, ofDual_toDual,
    OrderIso.symm_apply_apply, embed_cyl', Lat.form_tens, Lat.form_zero, v.shift_tens',
    penaltyForm, ofDual_dwrapR, OrderIso.symm_apply_apply]

def penaltyLeft :
    v.penalty t (B ⊗ᵦ D) (v.dbox t B D X ⊤) ≅ᵦ v.penalty t B X ⊗ᵦ D :=
  Bundle.transportFormIso _ _ (Iso.refl _) (by
    rw [Form.transport_refl, penalty_form, Bundle.tens_form, penalty_form,
      penaltyForm_dbox_left])

def penaltyRight :
    v.penalty t (B ⊗ᵦ D) (v.dbox t B D ⊤ Y) ≅ᵦ B ⊗ᵦ v.penalty t D Y :=
  Bundle.transportFormIso _ _ (Iso.refl _) (by
    rw [Form.transport_refl, penalty_form, Bundle.tens_form, penalty_form,
      penaltyForm_dbox_right])

@[simp] theorem penaltyLeft_fiber :
    (v.penaltyLeft t B D X).fiber = Iso.refl _ := rfl

@[simp] theorem penaltyRight_fiber :
    (v.penaltyRight t B D Y).fiber = Iso.refl _ := rfl

end OAI.NumberTheory.BSD.AC.BarePlace
