module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Gap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorCut

/-!
# Degree gaps on tensor cylinders
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory BSD.SharedCat
open scoped ZeroObject

universe u
variable {A : Arith.{u}} {X Y Z : A.C}

local infixr:70 " ⊗ₛ " => Subobject.tensor
variable {S T : Subobject X} {r : ℝ}

private theorem mass_sup (h : liftCut S ≤ liftCut T) :
    mass ((S ⊔ T : Subobject X) : A.C) = mass (T : A.C) := by
  rw [← size_liftCut, ← size_liftCut, liftCut_sup, sup_eq_right.mpr h]

theorem dgap_tensor_top (h : liftCut S ≤ liftCut T) (Y : A.C) [Bundle Y] :
    dgap (S ⊗ₛ (⊤ : Subobject Y)) (T ⊗ₛ ⊤) = dgap S T * mass Y := by
  unfold dgap
  rw [← Subobject.sup_tensor, subdeg_tensor_top, subdeg_tensor_top, mass_sup h]; ring

theorem dgap_top_tensor (Y : A.C) [Bundle Y] (h : liftCut S ≤ liftCut T) :
    dgap ((⊤ : Subobject Y) ⊗ₛ S) (⊤ ⊗ₛ T) = mass Y * dgap S T := by
  unfold dgap
  rw [← Subobject.tensor_sup, subdeg_top_tensor, subdeg_top_tensor, mass_sup h]; ring

theorem GapLE.tensor_top (h : GapLE S T r) (Y : A.C) [Bundle Y] :
    GapLE (S ⊗ₛ (⊤ : Subobject Y)) (T ⊗ₛ ⊤) (r * mass Y) where
  lift := by rw [liftCut_tensor, liftCut_tensor]; exact tensorCut_mono h.lift le_rfl
  le := by rw [dgap_tensor_top h.lift]; exact mul_le_mul_of_nonneg_right h.le (mass_nonneg _)

theorem GapLE.top_tensor (h : GapLE S T r) (Y : A.C) [Bundle Y] :
    GapLE ((⊤ : Subobject Y) ⊗ₛ S) (⊤ ⊗ₛ T) (mass Y * r) where
  lift := by rw [liftCut_tensor, liftCut_tensor]; exact tensorCut_mono le_rfl h.lift
  le := by rw [dgap_top_tensor _ h.lift]; exact mul_le_mul_of_nonneg_left h.le (mass_nonneg _)

variable [Bundle X] [Bundle Y]

theorem dgap_tensor_right (h : liftCut S ≤ liftCut T) (U : Subobject Y) :
    dgap (S ⊗ₛ U) (T ⊗ₛ U) = dgap S T * mass (U : A.C) := by
  unfold dgap
  rw [← Subobject.sup_tensor, subdeg_tensor, subdeg_tensor, mass_sup h]; ring

theorem dgap_tensor_left (U : Subobject Y) (h : liftCut S ≤ liftCut T) :
    dgap (U ⊗ₛ S) (U ⊗ₛ T) = mass (U : A.C) * dgap S T := by
  unfold dgap
  rw [← Subobject.tensor_sup, subdeg_tensor, subdeg_tensor, mass_sup h]; ring

theorem GapLE.tensor_right (h : GapLE S T r) (U : Subobject Y) :
    GapLE (S ⊗ₛ U) (T ⊗ₛ U) (r * mass (U : A.C)) where
  lift := by rw [liftCut_tensor, liftCut_tensor]; exact tensorCut_mono h.lift le_rfl
  le := by rw [dgap_tensor_right h.lift]; exact mul_le_mul_of_nonneg_right h.le (mass_nonneg _)

theorem GapLE.tensor_left (h : GapLE S T r) (U : Subobject Y) :
    GapLE (U ⊗ₛ S) (U ⊗ₛ T) (mass (U : A.C) * r) where
  lift := by rw [liftCut_tensor, liftCut_tensor]; exact tensorCut_mono le_rfl h.lift
  le := by rw [dgap_tensor_left _ h.lift]; exact mul_le_mul_of_nonneg_left h.le (mass_nonneg _)

variable {L U : Subobject Y}

theorem dgap_interval_left (hl : Saturated L) (hle : L ≤ U) (h : liftCut S ≤ liftCut T) :
    dgap (U ⊗ₛ S) (L ⊗ₛ ⊤ ⊔ U ⊗ₛ T) =
      (mass (U : A.C) - mass (L : A.C)) * dgap S T := by
  have m (S : Subobject X) :
      subdeg (L ⊗ₛ ⊤ ⊔ U ⊗ₛ S) =
        subdeg (L ⊗ₛ (⊤ : Subobject X)) + subdeg (U ⊗ₛ S) - subdeg (L ⊗ₛ S) := by
    have e : L ⊗ₛ ⊤ ⊓ U ⊗ₛ S = L ⊗ₛ S := by
      apply le_antisymm
      · rw [hl.tensor_eq_inf S]
        exact inf_le_inf le_rfl (Subobject.tensor_mono le_top le_rfl)
      · exact le_inf (Subobject.tensor_mono le_rfl le_top) (Subobject.tensor_mono hle le_rfl)
    exact eq_sub_of_add_eq (e ▸ subdeg_modular _ _)
  rw [dgap, sup_left_comm, ← Subobject.tensor_sup, m, m, sub_mul,
      ← dgap_tensor_left _ h, ← dgap_tensor_left _ h]
  rw [dgap,dgap,← Subobject.tensor_sup,← Subobject.tensor_sup]
  ring

theorem GapLE.interval_left (h : GapLE S T r) (hl : Saturated L) (hle : L ≤ U) :
    GapLE (U ⊗ₛ S) (L ⊗ₛ ⊤ ⊔ U ⊗ₛ T) ((mass (U : A.C) - mass (L : A.C)) * r) where
  lift := ((h.tensor_left U).mono le_rfl le_sup_right).lift
  le := by
    rw [dgap_interval_left hl hle h.lift]
    apply mul_le_mul_of_nonneg_left h.le
    rw [← size_liftCut, ← size_liftCut]
    exact sub_nonneg.mpr (size_mono (liftCut_mono hle))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H
