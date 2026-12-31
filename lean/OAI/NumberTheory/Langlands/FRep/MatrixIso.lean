module

public import OAI.NumberTheory.Langlands.FRep.Defs

/-!
# Equal matrices imply isomorphic representations
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FRep

open Module

variable {k : Type} [Field k] {G : Type*} [Group G]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {X Y : FRep k G}
  (b : Basis ι k X) (c : Basis ι k Y)

/-- If two representations have the same matrices in corresponding bases,
the basis equivalence intertwines the actions. -/
noncomputable def equivOfToMatrixEq
    (h : ∀ g, LinearMap.toMatrix b b (X.ρ g) = LinearMap.toMatrix c c (Y.ρ g)) :
    X.Equiv Y :=
  .mk (b.equiv c (.refl _)) fun g ↦ by
    apply (LinearMap.toMatrix b c).injective
    rw [LinearMap.toMatrix_comp _ b, LinearMap.toMatrix_comp _ c,
      LinearMap.toMatrix_basis_equiv, one_mul, mul_one, h]

lemma iso_of_toMatrix_eq
    (h : ∀ g, LinearMap.toMatrix b b (X.ρ g) = LinearMap.toMatrix c c (Y.ρ g)) :
    X.Iso Y :=
  ⟨equivOfToMatrixEq b c h⟩

end OAI.NumberTheory.Langlands.FRep
