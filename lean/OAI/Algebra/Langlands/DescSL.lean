module

public import Mathlib.Algebra.Module.Submodule.Ker

/-!
# Descending semilinear maps across surjections
-/

@[expose] public section

noncomputable section

namespace OAI.Algebra.Langlands

variable {R S : Type} [CommRing R] [CommRing S] {σ : R →+* S}
variable {M M' : Type} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module S M']
variable {N N' : Type} [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module S N']


variable {f : M →ₛₗ[σ] M'} {T P : Type} [CommRing T] [AddCommGroup P] [Module T P]
variable {ρ : R →+* T}

lemma exists_descSL (τ : S →+* T) [RingHomCompTriple σ τ ρ] (hσ : Function.Surjective σ)
    (hf : Function.Surjective f) (g : M →ₛₗ[ρ] P) (h : f.ker ≤ g.ker) :
    ∃ p : M' →ₛₗ[τ] P, ∀ x, p (f x) = g x := by
  have : Function.FactorsThrough g f := by
    intro x y he
    rw [← sub_eq_zero, ← map_sub]
    apply h
    rw [LinearMap.mem_ker, map_sub, he, sub_self]
  obtain ⟨p, hp⟩ := (Function.factorsThrough_iff _).mp this
  have e (x) : p (f x) = g x := congrFun hp.symm x
  refine ⟨⟨⟨p, ?_⟩, ?_⟩, e⟩
  · intro x y
    obtain ⟨x, rfl⟩ := hf x
    obtain ⟨y, rfl⟩ := hf y
    rw [← map_add, e, e, e, map_add]
  · intro s y
    obtain ⟨r, rfl⟩ := hσ s
    obtain ⟨x, rfl⟩ := hf y
    change p (σ r • f x) = _ • p (f x)
    rw [← map_smulₛₗ, e, e, map_smulₛₗ, RingHomCompTriple.comp_apply]

/-- Descend a semilinear map across a semilinear surjection. -/
def descSL (τ : S →+* T) [RingHomCompTriple σ τ ρ] (hσ : Function.Surjective σ)
    (hf : Function.Surjective f) (g : M →ₛₗ[ρ] P) (h : f.ker ≤ g.ker) : M' →ₛₗ[τ] P :=
  (exists_descSL τ hσ hf g h).choose

@[simp]
lemma descSL_apply (τ : S →+* T) [RingHomCompTriple σ τ ρ] (hσ : Function.Surjective σ)
    (hf : Function.Surjective f) (g : M →ₛₗ[ρ] P) (h : f.ker ≤ g.ker) (x : M) :
    descSL τ hσ hf g h (f x) = g x :=
  (exists_descSL τ hσ hf g h).choose_spec x

variable {p : M →ₗ[R] N}

/-- Descend a semilinear map across a linear surjection. -/
def descLinear (hp : Function.Surjective p) (g : M →ₛₗ[ρ] P) (h : p.ker ≤ g.ker) : N →ₛₗ[ρ] P :=
  descSL ρ Function.surjective_id hp g h

@[simp]
lemma descLinear_apply (hp : Function.Surjective p) (g : M →ₛₗ[ρ] P)
    (h : p.ker ≤ g.ker) (x : M) :
    descLinear hp g h (p x) = g x := descSL_apply ..

end OAI.Algebra.Langlands
