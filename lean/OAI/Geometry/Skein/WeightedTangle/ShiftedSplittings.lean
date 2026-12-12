import OAI.CategoryTheory.BigradedDG.Morita.SmoothingTriangles
import OAI.Geometry.Skein.WeightedTangle.CentralPotential

/-!
Shifted retracts specify a decomposition of crossing objects, together with a resolution condition
for a retraction of collision transport.
-/

namespace OAI.Geometry.Skein.WeightedTangle

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

set_option backward.isDefEq.respectTransparency false
open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
set_option genInjectivity false

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

set_option backward.isDefEq.lazyProjDelta false

variable {A B : OrdinaryTheory} {T : TwistedTheory A} {U : TwistedTheory B}
  {W : CollisionTransport T} {V : CollisionTransport U} {X : Labels} {s : WeightedTangle.Site M}

structure ShiftedRetract (R : Morita.BundledCategory) (x y : R) (d : Degree) where
  emb : R.cohomology x y
  pr : R.cohomology y x
  emb_gr : Morita.Homogeneous d emb
  pr_gr : Morita.Homogeneous (-d) pr
  fixed : pr ⋄ emb = R.underlying.one _

def ShiftedSum (R : Morita.BundledCategory) (z x y : R) (d : Degree) : Prop :=
  ∃ (u : ShiftedRetract R x z 0) (v : ShiftedRetract R y z d),
    u.emb ⋄ u.pr + v.emb ⋄ v.pr = R.underlying.one _

def CollisionRetraction.Resolves (D : CollisionRetraction W V) (z x y : ClosedTerm T.labels True s)
    (d : Degree) :
    Prop :=
  ∃ t : ClosedTerm U.labels True s,
    (T.laurent.category s).Isomorphic (T.laurent.eval ((D.down true).label.apply t))
      (T.laurent.eval z) ∧
    ShiftedSum (T.laurent.category s) (T.laurent.eval ((D.down false).label.apply t))
      (T.laurent.eval x) (T.laurent.eval y) d

abbrev TwistSystem.underlyingObj (T : TwistSystem A) (z : ClosedTerm T.labels True s) :
    A.interpretation.category s.forgetWeights :=
  A.interpretation.eval (T.forgetfulLabels.closedTerm z)

def SplitsCrossings (D : CollisionRetraction W V) : Prop :=
  ∀ {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M}
    (a b i : ClosedTerm T.labels True s)
    (j : A.interpretation.category s.forgetWeights)
    (_ : (A.interpretation.category s.forgetWeights).Crossing (T.underlyingObj a)
        (T.underlyingObj b) (T.underlyingObj i) j),
    ∃ y : ClosedTerm T.labels True s, (A.interpretation.category s.forgetWeights).Isomorphic
      (T.underlyingObj y) j ∧
      D.Resolves a i y Morita.BundledCategory.Crossing.smoothingShift ∧ D.Resolves b i y
        (-Morita.BundledCategory.Crossing.smoothingShift)

end

end OAI.Geometry.Skein.WeightedTangle
