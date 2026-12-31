module

public import OAI.NumberTheory.Langlands.PhaseData.PhaseRel
public import OAI.NumberTheory.Langlands.FinPlace.Row
public import OAI.NumberTheory.Langlands.FinPlace.PlacesContact

/-!
# Phase data at a finite place

Laws in `OAI.NumberTheory.Langlands.FinPlace.PhaseValid`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FinPlace

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] (v : FinPlace K)

/-- Folding metadata. -/
abbrev phaseData : PhaseData Gal(K/ℚ) where
  Row := v.Row
  row := v.row
  step := v.step
  e := v.ramIdx ℚ
  f := v.inertiaDeg ℚ
  L := logPrime v.p
  contact g h := v.contact (g * h⁻¹)

theorem phaseData_row : v.phaseData.row = v.row := rfl
theorem phaseData_step : v.phaseData.step = v.step := rfl
theorem phaseData_e : v.phaseData.e = v.ramIdx ℚ := rfl
theorem phaseData_f : v.phaseData.f = v.inertiaDeg ℚ := rfl
theorem phaseData_L : v.phaseData.L = logPrime v.p := rfl
theorem phaseData_contact (g h) : v.phaseData.contact g h = v.contact (g * h⁻¹) := rfl

theorem phaseData_rel {g h} :
    v.phaseData.Rel (v.row g) (v.row h) ↔ g * h⁻¹ ∈ v.decomp ℚ :=
  exists_step_row

end OAI.NumberTheory.Langlands.FinPlace
