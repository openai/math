module

public import OAI.AlgebraicGeometry.ZilberPink.AG.Morph
import OAI.NumberTheory.Transcendence.Analytic.Analytification

/-!
# Analytic topology properties of varieties
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

private lemma affine {Y S : Scheme.{0}} (π : Y ⟶ S) [LocallyOfFiniteType π]
    [IsAffine Y] [IsAffine S] (s : S.pt ℂ) : LocallyCompactSpace (π.An s) := by
  obtain ⟨n,hn,i,w,hi⟩ := Actual.hasAmbient π
  exact ((AffineSpace.anHomeomorph n s).isClosedEmbedding.comp
    (i.isClosedEmbedding_an w)).locallyCompactSpace

lemma locallyCompact_an {Y S : Scheme.{0}} (π : Y ⟶ S) [LocallyOfFiniteType π]
    [IsAffine S] (s : S.pt ℂ) : LocallyCompactSpace (π.An s) := by
  refine ⟨fun x n h => ?_⟩
  obtain ⟨j,hj⟩ := Y.affineCover.exists_eq x.val.support
  let f := Y.affineCover.f j
  have := affine (f ≫ π) s
  have g := f.isOpenEmbedding_an (π' := π) (s := s) rfl
  obtain ⟨y,rfl⟩ : x ∈ range (f.an rfl) := by rw [Scheme.Hom.range_an_support]; exact hj
  obtain ⟨k,hk,a,b⟩ := LocallyCompactSpace.local_compact_nhds y _ (g.continuous.continuousAt h)
  exact ⟨_, g.isOpenMap.image_mem_nhds hk, image_subset_iff.mpr a, b.image g.continuous⟩

open TopologicalSpace

variable (X : Type) [Var X]

instance : LocallyCompactSpace X :=
  (pointsHomeo X).locallyCompactSpace_iff.mpr (locallyCompact_an _ _)

instance : T2Space X := by
  have : T2Space (model X).ratPt := Actual.hausdorff _ _
  exact (pointsHomeo X).symm.t2Space

instance : SecondCountableTopology X := by
  have : SecondCountableTopology (model X).ratPt := Actual.second _ _
  exact (pointsHomeo X).secondCountableTopology

end OAI.AlgebraicGeometry.ZilberPink.AG
