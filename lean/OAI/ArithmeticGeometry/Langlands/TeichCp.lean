module

public import OAI.NumberTheory.Langlands.TiltOfCp

/-!
# Total Teichmüller function (for analytic domains)
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

variable {p : ℕ} [Fact p.Prime]

opaque cpTeichData (z : Tilt p (Cp p)) :
    { y : AinfC p // ∀ h : ‖z‖ ≤ 1,
      y = WittVector.teichmuller p (⟨z, h⟩ : unitBall (Tilt p (Cp p))) } := by
  by_cases h : ‖z‖ ≤ 1
  · exact ⟨WittVector.teichmuller p (⟨z, h⟩ : unitBall (Tilt p (Cp p))), fun _ ↦ rfl⟩
  · exact ⟨0, fun hh ↦ (h hh).elim⟩

/-- Teichmüller lift on unit ball; junk outside. -/
def cpTeich (z : Tilt p (Cp p)) : AinfC p := (cpTeichData z).1

lemma cpTeich_eq {z : Tilt p (Cp p)} (h : ‖z‖ ≤ 1) :
    cpTeich z = WittVector.teichmuller p (⟨z, h⟩ : unitBall (Tilt p (Cp p))) :=
  (cpTeichData z).2 h

lemma cpTeich_coe (z : unitBall (Tilt p (Cp p))) :
    cpTeich (z : Tilt p (Cp p)) = WittVector.teichmuller p z :=
  cpTeich_eq z.2

end OAI.ArithmeticGeometry.Langlands

