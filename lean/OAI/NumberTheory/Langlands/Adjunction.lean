module

public import OAI.NumberTheory.Langlands.Blocks.ArchIndLower
public import OAI.NumberTheory.Langlands.HilbRep.SmoothTo
public import OAI.NumberTheory.Langlands.HilbRepOps
public import OAI.LieTheory.Langlands.Lie

/-!
# A form of dual adjunction

If an irreducible unitary representation maps (smoothly) into a
normalized induction of unitary data with a twist, one obtains
a dense map in the opposite direction on replacing the twist
by its conjugate inverse.

This is an interface; it will follow via smooth transposition.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped ComplexConjugate

namespace IndSpec

variable {G P M : Type} [Group G] [Group P] [Group M]
  [TopologicalSpace G] [TopologicalSpace M] [IsMatrixLie G]
  (s : IndSpec G P M)

/-- Dual adjunction property. -/
def Adjunction : Prop :=
  ∀ {π : HilbRep G}, π.Unitary → π.Irred →
    ∀ {τ : HilbRep M}, τ.Unitary →
      ∀ (χ χ' : M →ₜ* ℂˣ), (∀ m, conj (χ m : ℂ) * (χ' m : ℂ) = 1) →
        ∀ T : π.Smooth →L[ℂ] τ, T ≠ 0 →
          (∀ p v, T (π.sρ (s.emb p) v) =
            (s.half p : ℂ) • (χ (s.proj p) : ℂ) • τ.ρ (s.proj p) (T v)) →
          (s.ind (τ.twist χ')).SmoothTo π

end IndSpec

/-- The dual adjunction for lower parabolic induction. -/
class HasArchAdjunction : Prop where
  lowerAdjunction {n : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)
    (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsArch K] :
    (s.lowerSpec K).Adjunction

namespace Blocks

export HasArchAdjunction (lowerAdjunction)

end Blocks

end OAI.NumberTheory.Langlands
