module

public import OAI.NumberTheory.Langlands.AG.WP.Pivot
public import OAI.NumberTheory.Langlands.AG.SmoothDefs
public import OAI.NumberTheory.Langlands.AG.SpaceRed
public import OAI.NumberTheory.Langlands.AG.AmpleDefs
public import OAI.NumberTheory.Langlands.AG.DimensionRelative

/-! # WP geometry -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.WP
open Space

structure Geometry {k : Type} [CommRing k] {X : Space k} {I : Type}
    [Finite I] (w : Weights I) (E : I → QC X) : Prop where
  cone_affine : Affine (coneProj E)
  cone_smooth : Smooth (coneProj E)
  openImm_punctured : OpenImm (punctured w E).ι
  surj_quotient : Function.Surjective (ptMap (quotient w E))
  proper_π : Proper (π w E)
  finitePresentation_π : FinitePresentation (π w E)
  relAmple : RelAmple (π w E) (line w E)
  flat_π : Flat (π w E)
  pure_π [Fintype I] {n : I → ℕ} :
    (∀ i, (E i).HasRank (n i)) → FibersPureDim (π w E) (∑ i, n i)
  closedImm : ClosedImm (embed w E)
  scheme [IsScheme X] : IsScheme (space w E)
  reduced [IsScheme X] : Reduced X → Reduced (space w E)
  irreducible [IsScheme X] :
    IrreducibleSpace X.Pt → IrreducibleSpace (space w E).Pt
  finite_cover (d : Pivot E) : FiniteMap (d.cover w)
  surj_cover (d : Pivot E) : Function.Surjective (ptMap (d.cover w))
  iso_u : IsIso ((Pivot.u : Pivot E).cover w)
  dense_u : Dense (boundary w E).nonvanishing
  chart_affine (d : Pivot E) : Affine ((d.chart w).ι ≫ π w E)
  slice_smooth (d : Pivot E) : Smooth (d.slice.ι ≫ coneProj E)

class API : Prop where
  geometry {k : Type} [CommRing k] {X : Space k} {I : Type}
    [Finite I] (w : Weights I) {E : I → QC X} (h : ∀ i, (E i).IsBundle) :
    Geometry w E

export API (geometry)

end OAI.NumberTheory.Langlands.AG.WP
