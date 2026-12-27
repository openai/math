module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Range
public import Mathlib.RepresentationTheory.Coinduced

/-!
# Compatibility of projections with coinduction

Will transport the projection through the second Weil restriction (to ℚ).
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Representation Representation
open scoped RepNotation

namespace BSD.Common.Twist

variable {H G k V W : Type*} [Group H] [Group G] [CommSemiring k]
variable [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]
variable {ρ : Representation k G V} {σ : Representation k H W}
variable {φ : H →* G} (F : ρ ≃ᵣ coind φ σ)
variable (f : Module.End k V) (e : Module.End k W)
variable (hf : ∀ g x, f (ρ g x) = ρ g (f x)) (he : ∀ g x, e (σ g x) = σ g (e x))
variable (compat : ∀ x g, (F (f x)).val g = e ((F x).val g))

include compat in
lemma coord_mem (x : LinearMap.range f) (g : G) : (F x).val g ∈ LinearMap.range e := by
  rcases x with ⟨_, x, rfl⟩
  exact ⟨_, (compat x g).symm⟩

def toProjected (compat : ∀ x g, (F (f x)).val g = e ((F x).val g)) :
    LinearMap.range f →ₗ[k] coindV φ (rangeRep σ e he) where
  toFun x := ⟨fun g => ⟨_, coord_mem F f e compat x g⟩,
    fun h g => Subtype.ext ((F x).property h g)⟩
  map_add' x y := by ext g; exact congrArg (fun z => z.val g) (map_add F _ _)
  map_smul' t x := by ext g; exact congrArg (fun z => z.val g) (map_smul F t _)

lemma bijective (idem : IsIdempotentElem e) :
    Function.Bijective (toProjected F f e he compat) := by
  constructor
  · intro x y h
    apply Subtype.ext
    apply F.toLinearEquiv.injective
    ext g
    exact congrArg (fun z => (z.val g).val) h
  · intro y
    let z : coindV φ σ := ⟨fun g => y.val g, fun h g => congrArg Subtype.val (y.property h g)⟩
    refine ⟨⟨f (F.symm z), _, rfl⟩, ?_⟩
    ext g
    change (F (f (F.symm z))).val g = _
    rw [compat, F.apply_symm_apply]
    change e (y.val g) = (y.val g)
    obtain ⟨_, t, rfl⟩ := y.val g
    exact congrArg (fun u => u t) idem

include F compat in
/--
If a projection is compatible with the identification with a coinduced representation,
the projection on the big group is the coinduction of that on the small one.
-/
public theorem equiv_coind_range (idem : IsIdempotentElem e) :
    Nonempty (rangeRep ρ f hf ≃ᵣ coind φ (rangeRep σ e he)) := by
  refine ⟨.ofLinearEquiv (.ofBijective _ (bijective F f e he compat idem)) ?_⟩
  intro g x
  ext g'
  exact congrArg (fun z => z.val g') (F.comm g x)

end BSD.Common.Twist

end OAI.NumberTheory.BirchSwinnertonDyer
