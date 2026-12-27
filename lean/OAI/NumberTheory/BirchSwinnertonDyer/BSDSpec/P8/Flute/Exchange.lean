module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Flute.Tune
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Factor

/-!
# Exchange gallery and Frobenius formulations
-/

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Flute

open CategoryTheory Filter Abelian Trace BSD BSD.Common
open scoped TensorProduct RepNotation

public lemma exchange (A : AV ℚ) {E : Type} [Field E] [CharZero E] [FiniteDimensional ℚ E]
    {ρ : E →ₐ[ℚ] ℚ ⊗[ℤ] End A.toGS} {e} (h : Gallery ρ e) :
    ∃ ρ' e', Gallery ρ' e' ∧ ∀ σ, coeffEquiv A.toGS (e' σ) = e σ := by
  let f := (coeffEquiv A.toGS).symm
  let g : ℚ ⊗[ℤ] End A.toGS →ₐ[ℚ] ℚ ⊗[ℤ] End A.spec :=
    Algebra.TensorProduct.map (.id ℚ ℚ)
      (endEquiv A.toGS).symm.toRingHom.toIntAlgHom
  have k x : f (up x) = up (g x) := by
    induction x with
    | add _ _ a b => simp only [map_add,a,b]
    | tmul => rfl
  refine ⟨g.comp ρ,fun σ => f (e σ), ⟨?_,?_,?_⟩, fun σ => f.symm_apply_apply _⟩
  · intro σ; rw [← map_mul,h.idem]
  · intro σ τ ne; rw [← map_mul,h.ortho ne,map_zero]
  · intro x; simp_rw [← map_smul]
    rw [AlgHom.comp_apply, ← k, ← h.eq]
    simp_rw [finsum_eq_sum_of_fintype,map_sum]

open Polynomial

public lemma good_dual [Places ℚ] {V : Rho (Galois ℚ)} {a b : ℕ → ℂ} (v : FPlace ℚ)
    (hi : v.inertia ≤ V.ρ.ker)
    (hp : (V.ρ v.arithFrob).charpoly =
      X^2 - C (a v.q) * X + C (v.q * b v.q)) : Good a b V.dual v.toPrime := by
  intro w
  obtain ⟨σ,h⟩ := Prolong.conjugate v w
  constructor
  · intro g hg
    rw [← MonoidHom.mem_ker, Rho.ker_dual]
    have n : V.ρ.ker.Normal := inferInstance
    simpa [mul_assoc] using n.conj_mem _
      (hi ((Prolong.inertia_iff v w h g).mp hg)) (σ⁻¹)
  · intro g hg
    have e0 : V.ρ _ = 1 := hi ((Prolong.arithmetic_iff v w h g).mp hg)
    have e : V.ρ (σ * g * σ⁻¹) = V.ρ v.arithFrob := by
      rw [← one_mul (V.ρ v.arithFrob), ← e0, ← map_mul, inv_mul_cancel_right]
    rw [Prolong.q_eq, ← hp, ← e]
    rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (LinearMap.charpoly_monic _)]
    symm
    rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (LinearMap.charpoly_monic _)]
    congr 2
    change V.roots _ = V.dual.roots _
    rw [Rho.roots_conj,Rho.roots_dual,← Rho.roots_inv,inv_inv]

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Flute
