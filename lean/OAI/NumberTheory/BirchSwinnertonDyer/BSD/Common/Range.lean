module

public import OAI.NumberTheory.BirchSwinnertonDyer.RepBasic

/-!
# Projected representations on ranges

Use the plain `LinearMap.range` so the representation's space is also available
independently of the action and its equivariance proofs.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open scoped RepNotation

namespace BSD.Common

variable {R G V W : Type*} [CommSemiring R] [Monoid G]
variable [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]

variable (ρ : Representation R G V) (σ : Representation R G W)
variable (f : Module.End R V) (k : Module.End R W)
variable (hf : ∀ g v, f (ρ g v) = ρ g (f v)) (hk : ∀ g w, k (σ g w) = σ g (k w))

/-- Representation on the range of a commuting linear endomorphism. -/
def rangeRep (hf : ∀ g v, f (ρ g v) = ρ g (f v)) : Representation R G (LinearMap.range f) :=
  ρ.subrepresentation _ (by rintro g _ ⟨x, rfl⟩; exact ⟨_, hf g x⟩)

@[simp] theorem coe_rangeRep (g : G) (x : LinearMap.range f) :
    (rangeRep ρ f hf g x : V) = ρ g x := rfl

variable {ρ σ f k hf hk}

/-- Transport ranges along a linear equivalence intertwining the endomorphisms. -/
def rangeCongr (e : V ≃ₗ[R] W) (he : ∀ x, e (f x) = k (e x)) :
    LinearMap.range f ≃ₗ[R] LinearMap.range k :=
  e.ofSubmodules _ _ (by
    apply le_antisymm
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨_, (he x).symm⟩
    · rintro _ ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := e.surjective y
      exact ⟨_, ⟨x, rfl⟩, he x⟩)

@[simp] theorem rangeCongr_apply (e : V ≃ₗ[R] W) (he : ∀ x, e (f x) = k (e x))
    (x : LinearMap.range f) :
    (rangeCongr e he x : W) = e x := rfl

/-- Transport range representations along an equivalence respecting endomorphisms. -/
def rangeRep.congr (e : ρ ≃ᵣ σ) (he : ∀ x, e (f x) = k (e x)) :
    rangeRep ρ f hf ≃ᵣ rangeRep σ k hk :=
  .ofLinearEquiv (rangeCongr e.toLinearEquiv he) fun g x => Subtype.ext (e.comm g x)

/-- Forget the range restriction for the identity map. -/
def rangeRep.equivFull (h : f = 1) :
    rangeRep ρ f hf ≃ᵣ ρ :=
  .ofLinearEquiv (LinearEquiv.ofTop _ (by rw [h]; exact LinearMap.range_id)) fun _ _ => rfl

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
