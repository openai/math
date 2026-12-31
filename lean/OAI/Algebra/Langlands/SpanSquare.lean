module

public import OAI.NumberTheory.Langlands.Submodule

/-! Semilinear images in a square. -/

public section

namespace OAI.Algebra.Langlands

open NumberTheory.Langlands

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
variable {M N P Q : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [AddCommGroup Q]
  [Module R M] [Module S N] [Module T P] [Module U Q]
variable {σ : R →+* S} {τ : R →+* T} {σ' : T →+* U} {τ' : S →+* U}
variable {f : M →ₛₗ[σ] N} {g : M →ₛₗ[τ] P} {f' : P →ₛₗ[σ'] Q} {g' : N →ₛₗ[τ'] Q}

lemma spanMap_square (comm : ∀ m, g' (f m) = f' (g m)) (p : Submodule R M) :
    spanMap g' (spanMap f p) = spanMap f' (spanMap g p) := by
  refine eq_of_forall_ge_iff fun q ↦ ?_
  simp only [spanMap_le]
  have h : (q.comap g').comap f = (q.comap f').comap g := by
    ext; simp [comm]
  rw [h]

end OAI.Algebra.Langlands
