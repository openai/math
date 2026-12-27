module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.EtaleTopology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProperTopology
public import Mathlib.Topology.Covering.Basic

/-! Finite étale morphisms are covering maps. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry
namespace BSD.Common.Sch
open scoped Analytic

theorem NatHom.isCoveringMap_app {R : Type} [CommRing R] {X Y : Sch R} [IsSeparated Y.scheme.hom]
    (f : X ⟶ Y) [IsFinite f.scheme.left] [Etale f.scheme.left]
    {K : Type} [NontriviallyNormedField K] [ProperSpace K] (e : R →+* K) :
    IsCoveringMap (f.app e) := by
  have : IsSeparated X.scheme.hom := by rw [← Over.w f.scheme]; infer_instance
  have := X.t2Space_pt e
  have hp := f.isProperMap_app e
  have hl := f.isLocalHomeomorph_app e
  intro y
  have h (x : X.pt e) (_ : x ∈ f.app e ⁻¹' {y}) :
      ∃ φ : OpenPartialHomeomorph (X.pt e) (Y.pt e), x ∈ φ.source ∧ φ = f.app e := by
    obtain ⟨φ,hx,he⟩ := hl x
    exact ⟨φ,hx,he.symm⟩
  refine hp.isClosedMap.isEvenlyCovered_of_openPartialHomeomorph ?_ h
  exact (hp.isCompact_preimage isCompact_singleton).finite
    (.of_openPartialHomeomorph _ (Set.Subset.refl _) h)

end BSD.Common.Sch

end OAI.NumberTheory.BirchSwinnertonDyer
