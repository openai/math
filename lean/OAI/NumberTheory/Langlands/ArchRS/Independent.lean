module

public import OAI.RepresentationTheory.Langlands.PrincipalDense.Dense
public import OAI.NumberTheory.Langlands.ArchRS.Gamma
import all OAI.NumberTheory.Langlands.ArchRS.Gamma -- unfold rawData for its specification

/-!
# Independence of principal series in archimedean gamma

Statement for twists, implying the needed statement for pairs of
any two ranks. Neither genericity nor irreducibility is required.
-/

public section

namespace OAI.NumberTheory.Langlands.ArchRS

open RepresentationTheory.Langlands

open Arch

/-- Independence of the gamma factors. -/
class GammaIndependent : Prop where
  twistGamma_eq {n : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
    {χ χ' : Fin n → LocalChar K} {π : HilbRep (MGL n K)} [Nontrivial π]
    (h : (principal χ).SmoothTo π) (h' : (principal χ').SmoothTo π) (a : LocalChar K) :
      twistGamma χ a = twistGamma χ' a

export GammaIndependent (twistGamma_eq)

variable {n m : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]

theorem smoothTo_rawData_of_exists {π : HilbRep (MGL n K)}
    (h : ∃ χ, (principal χ).SmoothTo π) :
    (principal (rawData π)).SmoothTo π :=
  Classical.epsilon_spec h

theorem smoothTo_rawData [PrincipalDense] (π : HilbDual (MGL n K)) :
    (principal (rawData π.rep)).SmoothTo π.rep :=
  smoothTo_rawData_of_exists (PrincipalDense.exists_dense π.rep π.unitary π.irred)

variable [GammaIndependent] {χ χ' : Fin n → LocalChar K} {τ τ' : Fin m → LocalChar K}

theorem rawGamma_eq_left {π : HilbRep (MGL n K)} [Nontrivial π]
    (h : (principal χ).SmoothTo π) (h' : (principal χ').SmoothTo π)
    (τ : Fin m → LocalChar K) :
    rawGamma χ τ = rawGamma χ' τ := by
  simp only [rawGamma_twist, twistGamma_eq h h']

theorem rawGamma_eq {π : HilbRep (MGL n K)} [Nontrivial π] {σ : HilbRep (MGL m K)} [Nontrivial σ]
    (h : (principal χ).SmoothTo π) (h' : (principal χ').SmoothTo π)
    (g : (principal τ).SmoothTo σ) (g' : (principal τ').SmoothTo σ) :
    rawGamma χ τ = rawGamma χ' τ' := by
  rw [rawGamma_eq_left h h', rawGamma_comm, rawGamma_eq_left g g', rawGamma_comm]

theorem pairGamma_eq {π : HilbDual (MGL n K)} {σ : HilbDual (MGL m K)}
    (h : (principal χ).SmoothTo π.rep) (g : (principal τ).SmoothTo σ.rep) :
    pairGamma π σ = rawGamma χ τ :=
  rawGamma_eq (smoothTo_rawData_of_exists ⟨_, h⟩) h (smoothTo_rawData_of_exists ⟨_, g⟩) g

end OAI.NumberTheory.Langlands.ArchRS
