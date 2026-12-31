module

public import OAI.Algebra.Langlands.DescSL
public import Mathlib.Algebra.Module.Equiv.Basic

/-! Identify two quotients with the same kernel. -/

@[expose] public section

noncomputable section

namespace OAI.Algebra.Langlands

variable {R S : Type} [CommRing R] [CommRing S] {σ : R →+* S}
variable {M M' : Type} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module S M']
variable {N N' : Type} [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module S N']


variable {f : M →ₛₗ[σ] M'} {g : M →ₛₗ[σ] N'}

/-- Identify two semilinear quotients with the same kernel. -/
def descEquivSL (hσ : Function.Surjective σ)
    (hf : Function.Surjective f) (hg : Function.Surjective g) (h : f.ker = g.ker) :
    M' ≃ₗ[S] N' :=
  .ofLinearMap (descSL (RingHom.id S) hσ hf g h.le)
    (descSL (RingHom.id S) hσ hg f h.ge)
    (LinearMap.ext fun y ↦ by obtain ⟨x, rfl⟩ := hg y; simp)
    (LinearMap.ext fun y ↦ by obtain ⟨x, rfl⟩ := hf y; simp)

@[simp]
lemma descEquivSL_apply (hσ : Function.Surjective σ)
    (hf : Function.Surjective f) (hg : Function.Surjective g) (h : f.ker = g.ker) (x : M) :
    descEquivSL hσ hf hg h (f x) = g x :=
  descSL_apply (RingHom.id S) hσ hf g h.le x

end OAI.Algebra.Langlands
