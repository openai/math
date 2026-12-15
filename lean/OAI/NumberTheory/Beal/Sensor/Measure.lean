module

public import OAI.NumberTheory.Beal.Bose
public import OAI.NumberTheory.Beal.Profile.Radial

/-! Integrability for the stage radial measures. -/

public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Sensor

open Profile MeasureTheory Cone

variable [Bose] {B : Type} [Field B] [CharZero B] {p : Nat.Primes} (L : LocalModel B p)
  (I : Sector) (b : ℝ)

theorem μ_ae_pos : ∀ᵐ r ∂(L.μ I b), 0 < r :=
  Filter.Eventually.filter_mono (ae_mono (L.bose.μ_le_logHaar I b)) logHaar_ae_pos

theorem integral_ready {f : ℝ → ℝ} (hf : Radial 0 f) :
    Integrable f (L.μ I b) := by
  simpa using hf.integrable (μ_ae_pos L I b) (fun _ => L.bose.μ_Ici_lt_top I b)

end OAI.NumberTheory.Beal.Sensor
