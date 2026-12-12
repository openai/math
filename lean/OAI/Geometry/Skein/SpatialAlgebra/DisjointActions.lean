import OAI.Geometry.ExoticSphere.SlotAction.SlotGeometry
import OAI.Geometry.Skein.SpatialAlgebra.CylinderAlgebraOfDiagram
import OAI.Geometry.Skein.SpatialAlgebra.PhasePair

/-!
Unary operations supported in disjoint slots commute on a common tangle.
-/

/-! ## Disjoint slot commutation -/

namespace OAI.Geometry.Skein.SpatialAlgebra.PhasePair.Reflection

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 40000

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG PhasedTangle CylinderMovie
  ExoticSphere.Decomposition EnhancedSewing ExoticSphere.SlotAction

variable {S : PhasePair} (R : S.Reflection)
    {h : PhaseMode} {s t u : PhasedSite h}

attribute [local irreducible] Cochain.coh

private def sent (S : PhasePair)
    {M N : Manifold.Collars.CollaredPiece 2} {d : Background h M} {c : Background h N}
    (f : PhasedTangle.Unary d c) {x z}
    (p : applyUnary f x = z) (a : ((S.cylinderAlgebra h).cat d).cohomHom x x) :
    ((S.cylinderAlgebra h).cat c).cohomHom z z :=
  p ▸ (S.cylinderAlgebra h).send f a

private lemma sent_uno (f : UnaryOp s u)
    {x z} (p : f.obj x = z) (a : (R.diskAction.C s).cohomHom x x) :
    send R.diskAction f p a =
      sent S (PhasedTangle.phasedUnary f) (x := decoratedTangle x) (z := decoratedTangle z)
        (congrArg decoratedTangle p) a := by
  cases p
  exact Morita.toQuasiFunctor_cohomology (CategoryTheory.DG.toFun (SpatialAlgebra.phasedUnary
        (S.globalDiagram h) f)) x x a

private lemma sent_comm (S : PhasePair)
    {B : Bool → Manifold.Collars.CollaredPiece 2} {e : ∀ i, Background h (B i)}
    {N : Manifold.Collars.CollaredPiece 2} {c : Background h N}
    (f : PhasedTangle.Unary (e false) c) (g : PhasedTangle.Unary (e true) c) (K : Insertion e c)
    {x y z} (p : applyUnary f x = z) (q : applyUnary g y = z)
    (lf : slotL K y = f) (rg : slotR K x = g)
    {a : ((S.cylinderAlgebra h).cat _).cohomHom x x} {b : ((S.cylinderAlgebra h).cat _).cohomHom y
        y}
    (ha : Morita.Homogeneous 0 a) (hb : Morita.Homogeneous 0 b) :
    sent S f p a ⋄ sent S g q b = sent S g q b ⋄ sent S f p a := by
  subst f g z
  have h := (S.cylinderAlgebra _).exchange K ha hb
  rw [koszulSign_zero, one_smul] at h
  exact h

theorem espalier : DisjointCommute R.diskAction := by
  intro h s t u f g dis x y z p q a b ha hb
  let seed : InsertionSample (paired s t) (site u) := {
    placements := both f.embedding g.embedding
    disjoint_ranges := by
      rintro (_|_) (_|_) ne
      · exact (ne rfl).elim
      · exact dis
      · exact dis.symm
      · exact (ne rfl).elim
    inputs := both (decoratedTangle x) (decoratedTangle y)
    output := decoratedTangle z
    frame := both (p ▸ f.underlying.inner x.tangle) (q ▸ g.underlying.inner y.tangle)
  }
  have kl : slotL seed.insertion (decoratedTangle y) = PhasedTangle.phasedUnary f :=
    Insertion.insertionSample_ext rfl (fun _ => decoratedTangle x)
      (seed.insert_inputs.trans (congrArg decoratedTangle p).symm)
  have kr : slotR seed.insertion (decoratedTangle x) = PhasedTangle.phasedUnary g :=
    Insertion.insertionSample_ext rfl (fun _ => decoratedTangle y)
      (seed.insert_inputs.trans (congrArg decoratedTangle q).symm)
  rewrite [R.sent_uno, R.sent_uno]
  exact sent_comm S (e := paired s t) (PhasedTangle.phasedUnary f) (PhasedTangle.phasedUnary g)
    seed.insertion _ _ kl kr ha hb

end

end OAI.Geometry.Skein.SpatialAlgebra.PhasePair.Reflection
