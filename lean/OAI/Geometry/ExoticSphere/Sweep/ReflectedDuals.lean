import OAI.Geometry.ExoticSphere.Sweep.TraceDiagram
import OAI.Geometry.Skein.CylinderReflection
import OAI.Geometry.Skein.WeightedTangle.TwistSystem

/-!
State the duality and reflection conditions on cup and cap pairs used by the integral sweep.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace Sweep

open Manifold.Gluing Skein.FramedFamily Skein.PhasedTangle Skein.Cylinder Skein.WeightedTangle
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {A : OrdinaryTheory}

def HasDualsWithReflections (T : TwistedTheory A) : Prop :=
  ∀ (U : Manifold.Collars.OrientedManifold 2) [Nonempty U.X] (t : OrderedTriple)
    (z : ClosedTerm T.labels True (vacuumStrip U)),
    ∃ a : DualPair T.integral t z, a.SnakeIdentity (T.transport false) ∧
      ∀ x : DecoratedTangle (emptyBoundary U.cylinder), T.forgetfulLabels.closedTerm z =
        ClosedTerm.weightZero A.labels x →
        ∃ y : DecoratedTangle (emptyBoundary U.cylinder), y.field =
          gaugePull U.cylinder.inside.toOpenManifold (flipBand U) 1 x.field ∧
        (A.interpretation.category (vacuumStrip U)).Isomorphic (A.interpretation.eval
            (T.forgetfulLabels.closedTerm a.spectator))
          (A.interpretation.eval (ClosedTerm.weightZero A.labels y))

lemma HasDualsWithReflections.hasDuals {T : TwistedTheory A} (h : HasDualsWithReflections T)
    (U : Manifold.Collars.OrientedManifold 2) [Nonempty U.X] : HasDuals (T.transport false) U :=
  fun t z => (h U t z).imp fun _ => And.left

end Sweep

end

end OAI.Geometry.ExoticSphere
