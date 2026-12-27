module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.ThinLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.RecImpl.ReciprocityImpl

/-!
# A reciprocity constraint in the patch

Conclusion is simultaneous vanishing, to identify kernels. We do not
need compatibility of auxiliary generator normalizations across different
returning primes.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

open Nat (Primes)

variable {R ι : Type} [CommRing R] [TopologicalSpace R] [Tight R]
  [Fintype ι] [DecidableEq ι] {p : Primes} [Algebra ℤ_[p] R]
  {S : Finset Tape} {ρ : RepMat G ι R} {q r : Tape}
  {k : Type} [CommRing k] [Algebra R k] {x y : G → ι → k}

lemma Tour.reciprocity (h : Tour p S ρ)
    (hx : Primal S ρ x) (hy : North p S (Patch.twin p ρ) y)
    (hl : ∀ s ∈ S, s ≠ tape p → s ≠ q → s ≠ r →
      (∃ v, Spur ρ x s v) ∨ ∃ v, Spur (Patch.twin p ρ) y s v)
    (hb : ∀ s, s = q ∨ s = r →
      s ∈ S ∧ Returning p s ∧
      (∀ g, Inertia s g → ρ g = 1) ∧ ρ (frob s) = 1 ∧
      ∀ g, Inertia s g → y g = 0) :
    y (frob q) ⬝ᵥ x (tau p q) = 0 ↔ y (frob r) ⬝ᵥ x (tau p r) = 0 := by
  exact RecImpl.reciprocity h hx hy hl hb

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
