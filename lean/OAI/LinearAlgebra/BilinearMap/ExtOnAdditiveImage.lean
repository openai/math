module

public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Determining a symmetric bilinear map on a spanning additive image

The diagonal values on an additive generating set determine the cross terms by
polarization, provided doubling is injective in the target. Values of the generators
under arbitrary scalar multiples need not be supplied.
-/

public section

namespace OAI.LinearAlgebra.BilinearMap

variable {R E G N : Type*} [CommSemiring R] [AddCommMonoid E] [Module R E]
  [AddZeroClass G] [AddCommGroup N] [Module R N]

/-- Two symmetric bilinear maps agree if their diagonal values agree on a spanning
additive image and the target has no two-torsion. -/
theorem eq_of_diag_eq_on_spanning_additive_image
    {B D : E →ₗ[R] E →ₗ[R] N} (symmB : ∀ x y, B x y = B y x)
    (symmD : ∀ x y, D x y = D y x) (h₂ : Function.Injective fun z : N => z + z)
    (p : G →+ E) (hs : Submodule.span R (Set.range p) = ⊤)
    (hd : ∀ x, B (p x) (p x) = D (p x) (p x)) : B = D := by
  apply LinearMap.ext_on hs
  rintro _ ⟨x, rfl⟩
  apply LinearMap.ext_on hs
  rintro _ ⟨y, rfl⟩
  apply h₂
  have h := hd (x + y)
  simp only [map_add, LinearMap.add_apply, hd x, hd y, symmB (p y) (p x),
    symmD (p y) (p x)] at h
  simp only [add_assoc] at h
  have h' := add_left_cancel h
  simp only [← add_assoc] at h'
  exact add_right_cancel h'

end OAI.LinearAlgebra.BilinearMap
