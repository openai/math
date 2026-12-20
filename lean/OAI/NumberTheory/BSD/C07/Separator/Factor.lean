module

public import OAI.NumberTheory.BSD.C09.Wave.Phase
import OAI.NumberTheory.BSD.C07.Separator.Selector

public section

noncomputable section

namespace OAI.NumberTheory.BSD.PhaseGroup

local notation "Full" => (⊤ : PhaseGroup)

/-- Measurable choice of inverse representatives. -/
def factor (H : PhaseGroup) (g : Full) : UQuat :=
  (exists_coset_factor H).choose g

variable (H : PhaseGroup)

theorem measurable_factor : Measurable H.factor :=
  (exists_coset_factor H).choose_spec.1.comp measurable_subtype_coe

theorem factor_mul_mem (g : Full) : H.factor g * g ∈ H :=
  (exists_coset_factor H).choose_spec.2.1 g

theorem factor_mul (g h : Full) (hh : (h : UQuat) ∈ H) :
    H.factor (g*h) = H.factor g :=
  (exists_coset_factor H).choose_spec.2.2 g h hh

/-- Relabeling the phase by removing a representative of its coset on the left. -/
@[expose]
def demote (g : Full) : H := ⟨H.factor g * g, H.factor_mul_mem g⟩

theorem measurable_demote : Measurable H.demote :=
  (H.measurable_factor.mul measurable_subtype_coe).subtype_mk

theorem coe_demote (g : Full) :
    (H.demote g : UQuat) = H.factor g * g := rfl

theorem coe_demote_mul (g h : Full) (hh : (h : UQuat) ∈ H) :
    (H.demote (g*h) : UQuat) = (H.demote g : UQuat) * h := by
  rw [coe_demote, factor_mul H _ _ hh, coe_demote, mul_assoc]
  rfl

end OAI.NumberTheory.BSD.PhaseGroup
