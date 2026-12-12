import OAI.Geometry.ExoticSphere.Decomposition.HeightAndSeams
import OAI.Geometry.Skein.EnhancedSewing.Excision

/-!
Charts on disjoint pages fit together to describe the two sides of the cut.
-/

namespace OAI.Geometry.Skein.EnhancedSewing

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open ExoticSphere.Decomposition Manifold.Gluing Manifold.Cutting Set Function

set_option genInjectivity false

structure PageChart {W : Manifold.Collars.CompactPiece 3} (t : Manifold.Collars.Prism W) where
  cut : t.Equator
  prismParametrization : PrismParametrization cut
  mid (x : t.page.bd.X) : cut.tube (x, 0) = t.side (x, ⟨0, by norm_num⟩)
  top : range t.top ⊆ range cut.j
  bottom : range t.bottom ⊆ range cut.i

structure PageDecomposition {I : Type} {W : Manifold.Collars.CompactPiece 3}
    (w : Manifold.Collars.Split I W) (t : (i : I) → Manifold.Collars.Prism (w.part i)) where
  charts (i : I) : PageChart (t i)
  page : Manifold.Collars.CompactPiece 2
  incl (i : I) : Manifold.Collars.Partition (t i).page.body page
  pos (i : I) : Manifold.Collars.OrientedOnInterior (t i).page page (incl i).point
  union : Bijective (fun z : Σ i, (t i).page.X => (incl z.1).point z.2)
  cut : Equator W page
  prismParametrization : PrismParametrization cut
  via (i : I) (x : (t i).page.X) (v : ClosedTime) :
    prismParametrization.parametrize ((incl i).point x, v) = (w.incl i).point ((charts i).prismParametrization.parametrize (x, v))

variable {r : HeightSplitting} {p : SeamDecomposition r} {b : BarDecomposition p}
  {o : WestComplement p} {a : WestPages o}

structure EastCharts (c : CapDecomposition b) where
  barCharts : PageDecomposition b.bars b.prisms
  capCharts : PageDecomposition c.caps c.prisms

structure WestCharts (t : CompressedPages a) where
  leftChart : PrismParametrization t.leftEquator
  rightChart : PrismParametrization t.rightEquator

end

end OAI.Geometry.Skein.EnhancedSewing
