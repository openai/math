module

public import OAI.NumberTheory.Langlands.FRep.Defs

/-!
# Restriction along conjugate maps
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FRep

variable {k : Type} [Field k] {G H : Type*} [Group G] [Group H]
    (X : FRep k G) (i j : H →* G) (s : G) (h : ∀ g, s * i g = j g * s)

include h

/-- The equivalence induced by conjugate homomorphisms. -/
def conjMapEquiv : (X.comp i).Equiv (X.comp j) :=
  .mk (LinearEquiv.ofLinearMap (X.ρ s) (X.ρ s⁻¹)
    (show X.ρ s * X.ρ s⁻¹ = 1 by rw [← map_mul, mul_inv_cancel, map_one])
    (show X.ρ s⁻¹ * X.ρ s = 1 by rw [← map_mul, inv_mul_cancel, map_one])) (fun g => by
    refine LinearMap.ext fun x => ?_
    change X.ρ s (X.ρ (i g) x) = X.ρ (j g) (X.ρ s x)
    rw [← Module.End.mul_apply, ← map_mul, h g, map_mul]
    rfl)

@[simp] lemma conjMapEquiv_apply (x) :
    X.conjMapEquiv i j s h x = X.ρ s x := rfl

@[simp] lemma conjMapEquiv_symm_apply (x) :
    (X.conjMapEquiv i j s h).symm x = X.ρ s⁻¹ x := rfl

end OAI.NumberTheory.Langlands.FRep
