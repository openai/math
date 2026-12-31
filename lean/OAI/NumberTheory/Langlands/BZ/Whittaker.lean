module

public import OAI.NumberTheory.Langlands.BZ.Irr.Basic
public import OAI.NumberTheory.Langlands.Parabolic
public import OAI.NumberTheory.Langlands.AddCharacter

/-!
# Whittaker functionals and functions

With additive character ψ (usually assumed nontrivial), use upper
unitriangular equivariance via ψ(superdiagonal sum), not its inverse.
No irreducibility or admissibility needed for these definitions. In
particular we take the full space of functionals and span of associated
functions even without multiplicity one.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

variable {K : Type} [NontriviallyNormedField K] {n : ℕ}

section

variable (ψ : AddCharacter K) (π : SmRep (MGL n K))

/-- Whittaker functionals. -/
def wh : Submodule ℂ (π →ₗ[ℂ] ℂ) where
  carrier := {L | ∀ u ∈ MGL.unip n K, ∀ v : π,
    L (π.ρ u v) = (ψ (MGL.simpleSum u) : ℂ) * L v}
  zero_mem' := by simp
  add_mem' h₁ h₂ u hu v := by rw [LinearMap.add_apply, h₁ u hu, h₂ u hu, ← mul_add]; rfl
  smul_mem' a _ h u hu v := by
    rw [LinearMap.smul_apply, h u hu, smul_eq_mul, mul_left_comm]; rfl

lemma mem_wh (L : π →ₗ[ℂ] ℂ) :
    L ∈ wh ψ π ↔ ∀ u ∈ MGL.unip n K, ∀ v : π,
      L (π.ρ u v) = (ψ (MGL.simpleSum u) : ℂ) * L v := Iff.rfl

/-- Whittaker functions. -/
def Whittaker : Submodule ℂ (MGL n K → ℂ) :=
  Submodule.span ℂ {W | ∃ L ∈ wh ψ π, ∃ v : π, W = fun g => L (π.ρ g v)}

variable {ψ π}

lemma whittaker_mem {L : π →ₗ[ℂ] ℂ} (h : L ∈ wh ψ π) (v : π) :
    (fun g => L (π.ρ g v)) ∈ Whittaker ψ π :=
  Submodule.subset_span ⟨L, h, v, rfl⟩

/-- Associate Whittaker functions to vectors. -/
def whFn (L : wh ψ π) : π →ₗ[ℂ] (MGL n K → ℂ) where
  toFun v g := L.val (π.ρ g v)
  map_add' _ _ := by ext; rw [map_add, map_add]; rfl
  map_smul' _ _ := by ext; rw [map_smul, map_smul]; rfl

lemma whFn_mem (L : wh ψ π) (v : π) : whFn L v ∈ Whittaker ψ π :=
  whittaker_mem L.property v

lemma whFn_apply (L : wh ψ π) (v : π) (g : MGL n K) :
    whFn L v g = L.val (π.ρ g v) := rfl

end

/-- Generic irreducible: has a nonzero Whittaker functional with respect
to some (hence any) nontrivial additive character. -/
def Irr.Generic (x : Irr K) : Prop :=
  ∃ ψ : AddCharacter K, ψ ≠ 1 ∧ wh ψ x.rep ≠ ⊥

end OAI.NumberTheory.Langlands.BZ
