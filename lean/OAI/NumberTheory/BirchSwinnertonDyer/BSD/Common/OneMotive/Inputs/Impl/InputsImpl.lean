module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OneMotive.Endpoint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SemiAV
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GalDescent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Endpoint

/-!
# Proofs for the geometric inputs

Small bridge to the Arch exponential API and Galois action.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OneMotive.Inputs.Impl

open CategoryTheory Filter Topology

variable (Y : GS ℚ) [Y.IsSemiAV]

theorem endpoints : HasEndpoints Y := by
  refine ⟨Y.surjective_expOver_complex, Y.mapPts_injective qbarComplex, ?_⟩
  intro a M n v
  have h : Y.expOver ℂ (M.perZ v) ∈ (Y.mapPts qbarComplex).range := by
    rw [M.exp_perZ]
    exact ⟨_, Y.mapPts_extend qbarComplex _⟩
  exact Classical.epsilon_spec (Y.exists_endpoint qbarComplex _ h n)

theorem finite_free :
    Module.Finite ℤ Y.betti ∧ Module.Free ℤ Y.betti := by
  exact ⟨inferInstance, inferInstance⟩

theorem span : Submodule.span ℂ (Y.betti : Set (Y.LieOver ℂ)) = ⊤ := by
  exact Y.span_betti

theorem exp_conj (x : Y.LieOver ℂ) :
    Y.expOver ℂ ((Complex.conjAe.restrictScalars ℚ) • x) =
      (Complex.conjAe.restrictScalars ℚ) • Y.expOver ℂ x := by
  exact (Y.smul_expOver (Complex.conjAe.restrictScalars ℚ) Complex.continuous_conj x).symm

theorem exp_nat {Z : GS ℚ} [Z.IsSemiAV]
    (u : Y.bc (algebraMap ℚ ℂ) ⟶ Z.bc (algebraMap ℚ ℂ)) (x : Y.LieOver ℂ) :
    Z.expOver ℂ (u.lie x) = u.app (.id ℂ) (Y.expOver ℂ x) := by
  exact (u.app_exp x).symm

theorem gal_pts (σ : GalAbs ℚ) (x : Y.pts (AlgebraicClosure ℚ)) :
    ∀ᶠ τ in 𝓝 σ, τ • x = σ • x := by
  have hx : ∀ᶠ ρ : GalAbs ℚ in 𝓝 1, ρ • x = x :=
    Y.gal_eventually_smul x
  have ht : Tendsto (fun τ => σ⁻¹ * τ) (𝓝 σ) (𝓝 1) := by
    simpa only [inv_mul_cancel, id_eq] using
      (tendsto_const_nhds (x := σ⁻¹)).mul (tendsto_id (x := 𝓝 σ))
  filter_upwards [ht.eventually hx] with τ h
  calc
    τ • x = σ • ((σ⁻¹ * τ) • x) := by rw [mul_smul, smul_inv_smul]
    _ = σ • x := by rw [h]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OneMotive.Inputs.Impl
