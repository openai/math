module

public import OAI.NumberTheory.Langlands.BlochKato.ArtGeometry.CycleClass
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Geometry
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
public import OAI.NumberTheory.Langlands.AG.EmbeddingAPI
public import OAI.NumberTheory.Langlands.AG.Grass.API
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.TestChart
public import OAI.NumberTheory.Langlands.AG.Cartier
import OAI.NumberTheory.Langlands.BlochKato.ArtGeometry.Syzygy
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Splitting
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Flag
import OAI.NumberTheory.Langlands.AG.QC.BShortScheme
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Sign
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Shapes
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Focus
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.InkProduct

/-!
# Assembly of the classical (cycle and numerical) inputs
-/

namespace OAI.NumberTheory.Langlands.BlochKato.ArtGeometry

open AlgebraicGeometry.Langlands.EtaleTheory HTheory AG

set_option autoImplicit false

variable [AmpleAPI] [EmbeddingAPI] [Grass.API]

attribute [local instance] projectiveFacts palette shears

public theorem cycleAPI : CycleAPI := by
  refine ⟨resolutionLaw,?_⟩
  intro K R _ _ _ _ T e t z d s a E F H i p h
  cases isEmpty_or_nonempty z.left.Pt with
  | inl em => exact (t.vanish_empty s.toSP em _).allEq _ _
  | inr ne =>
    have add := Splits.adds (e.splits t.bundles) t.toBasic t.bundles (X := z)
    obtain ⟨x⟩ := ne
    have rank : F.r = E.r + H.r := by
      rw [← F.rank.fiberRank x,h.fiberRank,E.rank.fiberRank,H.rank.fiberRank]
    rw [rank,add s.toSP ⟨_,_,h⟩ E.rank (by rw [← rank]; exact F.rank) H.rank]

public theorem numbersAPI [TestChartAPI] [CartierAPI]
    (geometry : ∀ (K : Type) [Field K] [IsAlgClosed K], Geometry K) :
    NumbersAPI := by
  constructor
  · exact fun res _ e => e.numerical (geometry _) res
  · intro K R S _ _ _ _ _ _ res T U e e'
    have t := e.numerical (geometry K) res
    have u := e'.numerical (geometry K) res
    intro X Y Z d d'
    exact Climbing.equal (t.climbing u (e.splits t.bundles) (e'.splits u.bundles))

end OAI.NumberTheory.Langlands.BlochKato.ArtGeometry
