module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OneMotive.Endpoint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SemiAV
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OneMotive.Inputs.Impl.InputsImpl

/-!
# Geometric inputs

Small bridge to the Arch exponential API and Galois action.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OneMotive.Inputs

open CategoryTheory Filter Topology

variable (Y : GS ℚ) [Y.IsSemiAV]

theorem endpoints : HasEndpoints Y := by
  exact Impl.endpoints Y

theorem finite_free :
    Module.Finite ℤ Y.betti ∧ Module.Free ℤ Y.betti := by
  exact Impl.finite_free Y

theorem span : Submodule.span ℂ (Y.betti : Set (Y.LieOver ℂ)) = ⊤ := by
  exact Impl.span Y

theorem exp_conj (x : Y.LieOver ℂ) :
    Y.expOver ℂ ((Complex.conjAe.restrictScalars ℚ) • x) =
      (Complex.conjAe.restrictScalars ℚ) • Y.expOver ℂ x := by
  exact Impl.exp_conj Y x

theorem exp_nat {Z : GS ℚ} [Z.IsSemiAV]
    (u : Y.bc (algebraMap ℚ ℂ) ⟶ Z.bc (algebraMap ℚ ℂ)) (x : Y.LieOver ℂ) :
    Z.expOver ℂ (u.lie x) = u.app (.id ℂ) (Y.expOver ℂ x) := by
  exact Impl.exp_nat Y u x

theorem gal_pts (σ : GalAbs ℚ) (x : Y.pts (AlgebraicClosure ℚ)) :
    ∀ᶠ τ in 𝓝 σ, τ • x = σ • x := by
  exact Impl.gal_pts Y σ x

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OneMotive.Inputs
