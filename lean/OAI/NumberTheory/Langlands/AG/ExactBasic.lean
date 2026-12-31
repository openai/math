module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Exact pairs

Convenience notation for unbundled morphisms. Merely Mathlib `ShortComplex.Exact` and
`ShortComplex.ShortExact`; principally for use in abelian categories.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

variable {C : Type*} [Category* C] [HasZeroMorphisms C]
  {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}

/-- An unbundled exact short complex. -/
structure ExactPair (f : X ⟶ Y) (g : Y ⟶ Z) : Prop where
  zero : f ≫ g = 0
  exact : (ShortComplex.mk f g zero).Exact

/-- An unbundled short exact sequence. -/
structure SEPair (f : X ⟶ Y) (g : Y ⟶ Z) : Prop extends ExactPair f g where
  mono_f : Mono f
  epi_g : Epi g

/-- Bundle an exact pair. -/
abbrev ExactPair.sc (h : ExactPair f g) : ShortComplex C :=
  ShortComplex.mk f g h.zero

theorem SEPair.shortExact (h : SEPair f g) : h.toExactPair.sc.ShortExact :=
  ShortComplex.ShortExact.mk' h.exact h.mono_f h.epi_g

theorem ExactPair.of {S : ShortComplex C} (h : S.Exact) : ExactPair S.f S.g :=
  ⟨S.zero, h⟩

theorem SEPair.of {S : ShortComplex C} (h : S.ShortExact) : SEPair S.f S.g :=
  ⟨ExactPair.of h.exact, h.mono_f, h.epi_g⟩

end OAI.NumberTheory.Langlands.AG
