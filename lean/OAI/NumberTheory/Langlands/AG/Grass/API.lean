module

public import OAI.NumberTheory.Langlands.AG.Grass.Plucker
public import OAI.NumberTheory.Langlands.AG.Grass.Pullback
public import OAI.NumberTheory.Langlands.AG.SmoothDefs
public import OAI.NumberTheory.Langlands.AG.DimensionRelative

/-!
# Geometry of Grassmannians
-/

public section

namespace OAI.NumberTheory.Langlands.AG.Grass
open _root_.CategoryTheory QC Space

class API : Prop where
  representable_π {k : Type} [CommRing k] {X : Space k} (M : QC X) (r : ℕ) :
    Representable (π M r)
  scheme {k : Type} [CommRing k] {X : Space k} [IsScheme X] (M : QC X) (r : ℕ) :
    IsScheme (Grass M r)
  separated_π {k : Type} [CommRing k] {X : Space k} (M : QC X) (r : ℕ) :
    Separated (π M r)
  proper_π {k : Type} [CommRing k] {X : Space k} {M : QC X} (h : M.IsFinite) (r : ℕ) :
    Proper (π M r)
  smooth_π {k : Type} [CommRing k] {X : Space k} {M : QC X} (h : M.IsBundle) (r : ℕ) :
    Smooth (π M r)
  fibersPureDim_π {k : Type} [CommRing k] {X : Space k} {M : QC X} {n : ℕ}
      (h : M.HasRank n) (r : ℕ) :
    FibersPureDim (π M r) (r * (n-r))
  surjective_π {k : Type} [CommRing k] {X : Space k} {M : QC X} {n r : ℕ}
      (h : M.HasRank n) (hr : r ≤ n) :
    Function.Surjective (ptMap (π M r))
  closedImm_pre {k : Type} [CommRing k] {X : Space k} {M N : QC X} {f : M ⟶ N}
      (r : ℕ) (hf : Surjective f) :
    ClosedImm (pre r hf)
  closedImm_plucker {k : Type} [CommRing k] {X : Space k} (M : QC X) (r : ℕ) :
    ClosedImm (plucker M r)

export API (representable_π scheme separated_π proper_π smooth_π fibersPureDim_π
  surjective_π closedImm_pre closedImm_plucker)

end OAI.NumberTheory.Langlands.AG.Grass
