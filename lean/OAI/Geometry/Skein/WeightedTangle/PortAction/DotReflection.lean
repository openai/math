import OAI.Geometry.Skein.CupCap.Mates
import OAI.Geometry.Skein.SpatialAlgebra.CylinderAlgebraOfDiagram
import OAI.Geometry.Skein.WeightedTangle.PortAction.DotAction

/-!
Compatibility with insertion and stacking makes the dot action equivariant under reflection.
-/

/-! By `CupSystem` mate, at through (the stacking unit). -/

namespace OAI.Geometry.Skein.WeightedTangle.PortAction

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open PhasedTangle CylinderMovie SpatialAlgebra Cylinder CylinderReparam OAI.Algebra.BigradedComplex
  OAI.CategoryTheory.BigradedDG
open EnhancedSewing CupCap
variable {h : PhaseMode} [IntervalOperations] {Y : Manifold.Collars.OrientedManifold 2}

section
variable (A : CylinderAlgebra h) (b : PhasedTangle.Boundary h Y.toOpenManifold)

lemma coincides :
    (A.rightUnit (constantDecoration b)).val = (A.leftUnit (constantDecoration b)).val :=
  A.agrees fun _ _ => (rescale_constantDecoration _ _).trans (rescale_constantDecoration _ _).symm

omit [IntervalOperations] in
lemma map_unique {I : Type} {B : Morita.IndexedCategory I} {x y z : I}
    {f g : B.cohomHom x y} (i : Morita.CohomologyIso B y z)
    (e : i.val ⋄ f = i.val ⋄ g) :
    f = g := by
  rw [← Morita.id_cohomComp f, ← i.inverse_laws.2, Morita.cohomComp_assoc, e,
      ← Morita.cohomComp_assoc, i.inverse_laws.2, Morita.id_cohomComp]

lemma stack_unit_commutes (f : A.Hom (constantDecoration b) (constantDecoration b)) :
    A.span f (A.one (constantDecoration b)) rfl .half =
      A.span (A.one (constantDecoration b)) f rfl .half := by
  let i := A.leftUnit (constantDecoration b)
  have h := A.rightUnit_natural f
  rw [coincides] at h
  exact map_unique i (h.trans (A.leftUnit_natural f).symm)

end

section
variable {F : GlobalDiagram h} (s : IsLocal F)

include s in
lemma insertion_commutes (b : PhasedTangle.Boundary h Y.toOpenManifold)
    {x : DecoratedTangle (Boundary.unit b).signature}
    (e : constantDecoration b = x) (f : CupSystem.Hom F (constantDecoration b)
        (constantDecoration b)) :
    CupSystem.mapHom (slotL (CupSystem.concatReverse (Boundary.unit b) .half) x) f =
      CupSystem.mapHom (slotR (CupSystem.concatReverse (Boundary.unit b) .half)
          (constantDecoration b))
        (CupSystem.castEndpoints e e f) := by
  subst x
  have u := stack_unit_commutes s.cylinderAlgebra b f
  rw [CylinderAlgebra.span_one, CylinderAlgebra.one_span] at u
  exact u

include s in
lemma reflect_through {r : Mirror F} (u : CupSystem r)
    (b : PhasedTangle.Boundary h Manifold.Collars.planeDisk.toOpenManifold)
      (f : CupSystem.Hom F (constantDecoration b) (constantDecoration b)) :
    CupSystem.reflect r f =
      CupSystem.castEndpoints (mirror_constantDecoration b).symm (mirror_constantDecoration b).symm
        f := by
  have m := u.mate f
  erw [insertion_commutes s b (mirror_constantDecoration b).symm f] at m
  exact (u.reprRight (constantDecoration b) _).1 m.symm

end

open ThroughStrand OAI.CategoryTheory.StrictBar OAI.CategoryTheory.DG _root_.CategoryTheory

omit [IntervalOperations] in
lemma respects_dot {F : GlobalDiagram .bare}
    (f : category F ⟶ DGCat.opp.obj (category F))
    {y : DecoratedTangle ThroughStrand.unitBoundary.signature} (e : y = f.obj verticalArc)
    (d : ThroughStrand.End F) (n : CupSystem.Hom F y y)
    (h : mapH (f.map verticalArc verticalArc) d = CupSystem.castEndpoints e e n) :
    MapsClass f (x := verticalArc) (y := y) d n := by
  subst y
  exact ⟨rfl, h⟩

lemma StrandDot.symmetric {F : GlobalDiagram .bare}
    (a : StrandDot F) (s : IsLocal F) {r : Mirror F} (u : CupSystem r) :
    a.Symmetric r :=
  respects_dot (ThroughStrand.turn r) (ThroughStrand.turn_verticalArc r).symm _ _
    (reflect_through s u (unphasedBoundary ThroughStrand.spots) a.dot)

end

end OAI.Geometry.Skein.WeightedTangle.PortAction
