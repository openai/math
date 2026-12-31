module

public import OAI.NumberTheory.Langlands.LieAlg.LieSubgroup
public import Mathlib.Algebra.Lie.Semisimple.Defs

/-!
# Ideal lifting API

The simple factors of a compact Lie quotient lift (up to covering) to
Lie subgroups, normal in the identity component.
-/

public section
namespace OAI.GroupTheory.Langlands

open NumberTheory.Langlands

universe u v

/-- Ideal lifting from targets in universe `v` to sources in universe `u`. -/
class IdealLift : Prop where
  exists_simple_lift {G : Type u} {H : Type v}
      [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
      [Group H] [TopologicalSpace H] [IsCompactLie H]
      (f : G →ₜ* H) (hf : Function.Surjective f) (I : LieIdeal ℝ (LieAlg H))
      (hI : LieAlgebra.IsSimple ℝ I) :
    ∃ A : Subgroup G, IsCompactLie A ∧ ConnectedSpace A ∧
      Subgroup.connectedComponentOfOne G ≤ Subgroup.normalizer A ∧
      Function.Injective (LieAlg.map (f.comp A.subtypeₜ)) ∧
      Set.range (LieAlg.map (f.comp A.subtypeₜ)) = I

end OAI.GroupTheory.Langlands
