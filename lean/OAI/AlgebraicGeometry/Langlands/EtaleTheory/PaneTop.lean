module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CoverCompact
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CurveBeam
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CutTop
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Pane
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Immersion

/-!
# Top cohomology for finite-cover push
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space Site Function Sh
set_option autoImplicit false

variable [IntegralBC] [Concrete] {K : Type} [Field K] [IsAlgClosed K] {Y U C : Spc}

lemma EtaleBoundary.top {s : C ⟶ spec K} {i : Y ⟶ C} (b : EtaleBoundary s i)
    (hs : Proper s) (hi : OpenImm i) (A : Sh EtaleTheory.etale C) :
    Bijective ((A.uncut (Spatial.chart hi)).H 2) := by
  have := hs.finiteType.representable.scheme
  have := finite_field_points b.finite
  refine uncut_top hs.separated _ _ (margin_finite hs.finiteType.locallyFiniteType hs.separated
    hi.pt.isOpen_range.isClosed_compl ?_ (fun p hp => ?_))
  · rw [b.complement]
    exact Set.finite_range _
  · exact A.rim_hit _ ((hit_immersion hi.immersion p).mpr (by simpa using hp))

variable [LynFacts] [CurveBeam] [CoverCompactAPI]

lemma Sh.pane_top {ℓ : ℕ} [Fact ℓ.Prime] (inv : InvertibleOn (spec K) ℓ)
    {j : U ⟶ Lyn (spec K)} (hj : OpenImm j) (hu : Nonempty U.Pt)
    {g : Y ⟶ U} (hg : FiniteMap g) (he : Etale g) (hy : ConnectedSpace Y.Pt)
    {A : Sh etale (Lyn (spec K))} (a : A.Extension j ((residue etale Y ℓ).image g 0)) :
    Nat.card (A.H 2) = ℓ := by
  have := (Lyn.facts (spec K)).proper.finiteType.representable.scheme
  have := hj.scheme
  obtain ⟨c,⟨b⟩⟩ := CoverCompactAPI.field hj hu hg he
  have hi := hj.base c.sq.flip
  obtain ⟨e⟩ := pane_H ((residue etale c.C ℓ).cut_extension (Spatial.chart hi))
    a c.sq c.finite hj.immersion 2
  rw [Nat.card_congr e.toEquiv, Nat.card_congr
    (Equiv.ofBijective _ (b.top c.curve.proper hi (residue etale c.C ℓ)))]
  refine CurveBeam.top c.curve ?_ inv
  rw [connectedSpace_iff_univ, ← b.dense.closure_range]
  exact (isConnected_range (continuous_ptMap _)).closure

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
