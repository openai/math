import OAI.CategoryTheory.BarDegree
import OAI.CategoryTheory.BigradedDG.Morita.CorepresentablePairing

/-!
Tensoring with the cofiber of the marked map computes the mapping cone of pairing with the point.
-/

/-!
## Residual cone identity

Arbitrary pointed bimodule, not just algebra case.
-/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

lemma ConeBound.pre_bij_iff {X Y Z : Cochain} {f : CohomologyMap X Y} {g : CohomologyMap Y Z}
    {h : CohomologyMap X Z} (b : Function.Bijective f) (e : ∀ x, g (f x) = h x)
    (n : ℤ) :
    ConeBound n g ↔ ConeBound n h :=
  ⟨fun Hg => (ConeBound.of_bij b).post Hg e, fun Hh =>
    (ConeBound.of_bij (f.inv_bijective b)).post Hh fun y => by
      rw [← e, CohomologyMap.apply_inv]⟩

namespace PointedBimodule

variable {I J : Type} {A : IndexedCategory I} {B : IndexedCategory J} {i : I} {j : J}
    (P : PointedBimodule A B i j) (M : Morita.RightModule A)

abbrev pointMap : (A.diagonal.underlying.left i).Morphism (P.bimodule.underlying.left j) :=
  Bimodule.colNT P.point_degree

def pointCofiber : Morita.LeftModule A :=
  Bimodule.fromLeft P.pointMap.coneL
    (P.pointMap.cone_unital (A.diagonal.unital.b i) (P.bimodule.unital.b j))

abbrev tensorPointMap : Hom ((M ⊚ A.diagonal).c () i) ((M ⊚ P.bimodule).c () j) :=
  (P.pointMap.barMap (M.underlying.right ())).onBar

lemma tensorPointMap_pairRight (x : M.cohomology () i) :
    mapH (P.tensorPointMap M) (x ⋈ A.diagonalUnit i) = P.pairRight M x := by
  have s : mapH (P.pointMap.hom i) (A.diagonalUnit i) = P.point :=
    (Bimodule.colNT_h P.point_degree _ (A.one i)).trans (one_leftAction _)
  have u : mapH (P.tensorPointMap M) (x ⋈ A.diagonalUnit i) =
      barPairing (Q := P.bimodule) (show M.cohomology () i from mapH (M.c _ _).id x)
        (mapH (P.pointMap.hom i) (A.diagonalUnit i)) :=
    (P.pointMap.barMap (M.underlying.right ())).map_pairing i x _
  rw [u, s, mapH_id]
  rfl

def tensorPointCone :
    Iso ((M ⊚ P.pointCofiber).c () ()).cx (P.tensorPointMap M).cone :=
  BarDegree.barConeIso (M.underlying.right ()) P.pointMap

lemma pointCofiber_bound_iff (n : ℤ) :
    (M ⊚ P.pointCofiber).VanishesBelow n ↔ ConeBound n (P.pairRight M) := by
  have q (x : M.cohomology () i) :
      (CohomologyMap.ofMap (P.tensorPointMap M)) (M.rightUnit.symm.cohomMap x)
      = P.pairRight M x := by
    rw [Bimodule.rightUnit_symm]
    exact P.tensorPointMap_pairRight M x
  rw [←ConeBound.pre_bij_iff (M.rightUnit.symm.bijective () i) q, Cone.bound_iff,
      vanishesBelow_iff_lower]
  exact
    ⟨fun h => (P.tensorPointCone M).vanishesBelow (vanishesBelow_iff_lower.mp (h ..)),
     fun h _ _ => vanishesBelow_iff_lower.mpr ((P.tensorPointCone M).symm.vanishesBelow h)⟩

end PointedBimodule

end

end OAI.CategoryTheory.BigradedDG.Morita
