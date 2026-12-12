import OAI.CategoryTheory.DG.GrassmannH.HomogeneousMaps
import OAI.Geometry.Skein.SpatialAlgebra.CylinderAlgebraOfDiagram

/-!
Transport of marked classes respects composition and the actions on both sides.
-/

namespace OAI.CategoryTheory.BigradedDG.MarkedRepresentation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory DG
open OAI.Algebra.BigradedComplex BigradedDG

namespace Transport

abbrev transportClass {X Y : CohomologyCat} (a : X ⟶ Y) {i j}
    (x : X.dg.grassmannHom i j) : Y.dg.grassmannHom (a.obj i) (a.obj j) :=
  GrassmannH.map a.map x

lemma transportClass_heq {X Y : CohomologyCat} (a : X ⟶ Y) {i j i' j'}
    (hi : i = i') (hj : j = j')
    {x : X.dg.grassmannHom i j} {x' : X.dg.grassmannHom i' j'}
    (hx : HEq x x') : HEq (transportClass a x) (transportClass a x') := by
  subst i j
  rw [eq_of_heq hx]

lemma transportClass_chain {X Y Z : CohomologyCat}
    (a : X ⟶ Y) (m : Y ⟶ Z) (r : X ⟶ Z) (h : a ≫ m = r)
    {i j} (x : X.dg.grassmannHom i j) :
    HEq (transportClass r x) (transportClass m (transportClass a x)) := by
  subst r
  exact heq_of_eq (GrassmannH.map_comp m.map a.map x)

lemma transportClass_L {X Y : CohomologyCat} {i i'} (x : X.dg.grassmannHom i i') (j : Y.Obj) :
    transportClass (CohomologyCat.factorL X j) x = GrassmannH.pair x (GrassmannH.one Y.dg j) := by
  rw [← GrassmannH.post_product]
  unfold GrassmannH.one
  rw [GrassmannH.post_pure_right _ x (Y.dg.one_degree j)]
  exact congrArg (GrassmannH.map · x) (DFunLike.ext _ _ (CohomologyCat.factorL_map j))

lemma transportClass_R {X Y : CohomologyCat} (i : X.Obj) {j j'} (y : Y.dg.grassmannHom j j') :
    transportClass (CohomologyCat.factorR i Y) y = GrassmannH.pair (GrassmannH.one X.dg i) y := by
  rw [← GrassmannH.post_product]
  unfold GrassmannH.one
  rw [GrassmannH.post_pure_left _ (X.dg.one_degree i) y]
  exact congrArg (GrassmannH.map · y) (DFunLike.ext _ _ (CohomologyCat.factorR_map i))

lemma transportClass_named {X Y Z : DG.DGCat} (a : X ⟶ Y)
    (m : Y.marked ⟶ Z.marked) (r : X ⟶ Z)
    (h : MarkedDG.strict a ≫ m = MarkedDG.strict r)
    {i j} (x : GrassmannHomH X i j) :
    HEq (GrassmannH.via r x) (transportClass m.cohomology (GrassmannH.via a x)) := by
  refine transportClass_chain (CohomologyCat.Q.map a) m.cohomology (CohomologyCat.Q.map r) ?_ x
  rw [← CohomologyCat.strict_cohomology, ← MarkedDG.comp_cohomology, h,
      CohomologyCat.strict_cohomology]

open OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.Skein.PhasedTangle
  OAI.Geometry.Skein.CylinderMovie OAI.Geometry.Skein.SpatialAlgebra

variable {h : PhaseMode} {F : GlobalDiagram h} (s : IsLocal F)
variable {M : Geometry.Manifold.Collars.CollaredPiece 2}
  {R : Bool → Geometry.Manifold.Collars.CollaredPiece 2} {d : ∀ i, Background h (R i)}
  {g : Background h M}
variable (o : Insertion d g)
variable {X : DG.DGCat}
  (p : X ⟶ (actual F (d false)).toCategory ⊗ (actual F (d true)).toCategory)
  (r : X ⟶ (actual F g).toCategory)
  (square : MarkedDG.strict p ≫ s.pair o = MarkedDG.strict r)
  {i i' : X.Obj} (z : GrassmannHomH X i i')

include square

lemma left {x x'} (a : (actual F (d false)).grassmannHom x x') (y : DecoratedTangle (d true))
    (hi : p.obj i = (x, y)) (hj : p.obj i' = (x', y))
    (he : HEq (GrassmannH.via p z)
      (GrassmannH.pair a (GrassmannH.one (actual F (d true)) y))) :
    HEq (GrassmannH.via r z) (GrassmannH.via (push F (slotL o y)) a) :=
  (transportClass_named p _ r square z).trans
    ((transportClass_heq (s.pair o).cohomology hi hj
      (he.trans (heq_of_eq (transportClass_L
        (X := (actual F (d false)).asBimoduleObject) (Y := (actual F (d true)).asBimoduleObject)
        a y).symm))).trans
      (transportClass_chain _ _ _ (s.pair_mat_slotL o y) a).symm)

lemma right (x : DecoratedTangle (d false)) {y y'} (b : (actual F (d true)).grassmannHom y y')
    (hi : p.obj i = (x, y)) (hj : p.obj i' = (x, y'))
    (he : HEq (GrassmannH.via p z)
      (GrassmannH.pair (GrassmannH.one (actual F (d false)) x) b)) :
    HEq (GrassmannH.via r z) (GrassmannH.via (push F (slotR o x)) b) :=
  (transportClass_named p _ r square z).trans
    ((transportClass_heq (s.pair o).cohomology hi hj
      (he.trans (heq_of_eq (transportClass_R
        (X := (actual F (d false)).asBimoduleObject) (Y := (actual F (d true)).asBimoduleObject)
        x b).symm))).trans
      (transportClass_chain _ _ _ (s.pair_mat_slotR o x) b).symm)

end Transport

end

end OAI.CategoryTheory.BigradedDG.MarkedRepresentation
