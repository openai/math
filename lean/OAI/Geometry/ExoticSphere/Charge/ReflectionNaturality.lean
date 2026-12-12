import OAI.Geometry.ExoticSphere.Charge.VacuumReflection
import OAI.Geometry.ExoticSphere.Excision.BoundarySquares

/-!
The pointed chamber comparisons give naturality of the reflected diagonal.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 30000
namespace Charge.Diagonal
open _root_.CategoryTheory Category Skein.SpatialAlgebra CollarSlots Skein.EnhancedSewing
  Decomposition OAI.CategoryTheory.DG ExteriorAction Excision.ChamberSquare

variable {h : PhaseMode} {F : GlobalDiagram h} {M : Mirror F}
variable {x y z : Singleton h}

private lemma unique {p f g} (u : OppositeTransfer M x y p f) (v : OppositeTransfer M x y p g) :
    f = g := by
  obtain ⟨a, t, e⟩ := u
  obtain ⟨b, r, d⟩ := v
  have : IsIso (y.compareWithContext F) :=
    (Under.isoMk (f := y.pointedPhasedFiber F) (g := y.labeledContext.pointedValue F)
      (asIso (Skein.Collar.ComparisonSpan.includeGeometricFiber F y.site)) (Under.w (y.compareWithContext F))).isIso_hom
  rw [← cancel_mono (Excision.ChamberSquare.opposite.map (y.compareWithContext F)), e, d,
      t.unique r]

private lemma extendSwitch {p q f g} (u : OppositeTransfer M x y p f)
    (v : Transfer (F := F) y z q g) :
    OppositeTransfer M x z (p.comp q) (f ≫ Excision.ChamberSquare.opposite.map g) := by
  obtain ⟨a, t, e⟩ := u
  obtain ⟨b, r, d⟩ := v
  exact ⟨_, t.comp_opposite r,
    by rw [assoc,← Excision.ChamberSquare.opposite.map_comp,d,Excision.ChamberSquare.opposite.map_comp,← assoc,e,assoc]⟩

private lemma opposite {s t : PointedCategory} (f : s ⟶ t) :
    DerivedBimodule.quasiFunctorClass (mapEnd (Excision.ChamberSquare.opposite.map f)) =
      (DerivedBimodule.quasiFunctorClass (mapEnd f)).opposite := by
  rw [mapEnd, mapEnd, opp_opposite, DerivedBimodule.quasiFunctorClass_ho,
      DerivedBimodule.quasiFunctorClass_ho,
      CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.opposite_ofFunctor]
  rfl

open Excision.ChamberSquare.SingletonComparison

variable {S : PhasePair} (R : S.Reflection)

private abbrev markedReverseDiagonal (A : Manifold.Collars.CollaredPiece 2) :
    Manifold.Collars.OrientedEmbedding A.neg.inside.neg A.inside :=
  reorientPlace A.neg _ A.cell.orientation.neg_neg.symm

private lemma reflection_compatible (A : Manifold.Collars.CollaredPiece 2) :
    OppositeTransfer (R.mirror .lifted) (Excision.ChamberSquare.singleton A.neg)
      (Excision.ChamberSquare.singleton A) (markedReverseDiagonal A) (reverseOpposite R A) :=
  reorient_oppositeTransfer R A.neg _ A.cell.orientation.neg_neg.symm

private lemma square {A B : Manifold.Collars.CollaredPiece 2} (p : Embedding A B) :
    post (M := A.neg) (N := B.neg) R p.neg ≫ reverseOpposite R B =
      reverseOpposite R A ≫ Excision.ChamberSquare.opposite.map (post R p) :=
  unique ((post_transfer (M := A.neg) (N := B.neg) R p.neg).comp_opposite
      (reflection_compatible R B))
    (extendSwitch (reflection_compatible R A) (post_transfer R p))

theorem reflectionNaturality : ReflectionNaturality R.diskAction where
  iso A := by
    rw [oppositeIdentification, ← quasiFunctorClass_reverseOpposite R A]
    have : IsIso (reverseOpposite R A).right := reorient_iso ..
    exact DerivedBimodule.quasiFunctorClass_iso (certify (f := reverseOpposite R A)
        (WeakEq.iso (reverseOpposite R A).right).1).hom
  square {A B} p := by
    have k := congrArg (fun f => DerivedBimodule.quasiFunctorClass (mapEnd f)) (square R p)
    rw [mapEnd_comp, mapEnd_comp, DerivedBimodule.quasiFunctorClass_comp,
        DerivedBimodule.quasiFunctorClass_comp,
      Diagonal.opposite, quasiFunctorClass_post, quasiFunctorClass_reverseOpposite, quasiFunctorClass_reverseOpposite, quasiFunctorClass_post] at k
    exact k

end Charge.Diagonal

end

end OAI.Geometry.ExoticSphere
