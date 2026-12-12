import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Finsupp.BigOperators
import OAI.Geometry.ExoticSphere.CoreProfile
import OAI.Geometry.Skein.Sector.PairedSupertrace
import OAI.Geometry.Skein.SeparatingCut.TimeChange
import OAI.LinearAlgebra.Descent.Factorization

/-!
Closing a cylinder by upper and lower fillings defines a linear map to the closed skein module.
-/

/-! ## Ordinary disk sector comparison theorem -/

namespace OAI.Geometry.ExoticSphere

open scoped ContDiff _root_.Manifold _root_.Topology Function Matrix
open Function Set
noncomputable section
namespace SectorClosure
open Skein Skein.SeparatingCut Skein.DiskReading Skein.Sector.Meridian.Transport
open ParallelCore Skein.Sector

structure DottedTheory (H : BallOperations) where
  dot : DotAction H
  laws : EvaluationLaws H
  dotLaws : dot.SlideLaws
  ranks : CorePair.FiberModels H dot

variable {H : BallOperations} (id0 : Reparametrization.PreservesIdentity H)

variable (A : DottedTheory H)

abbrev zeroCut : CutAngle := ⟨0, by norm_num [levels]⟩

def semicircle := mainArc zeroCut zeroCut

abbrev emptyProfile := Meridian.PhasedBoundaryLink.empty Tube.tubeRadius

abbrev pairedProfile := Tube.pairedProfile

lemma semicircle_endpoints : semicircle.lo = 0 ∧ semicircle.hi = Real.pi :=
  ⟨rfl, (show Real.pi+0 = _ from add_zero _)⟩

end SectorClosure

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped ContDiff _root_.Manifold _root_.Topology Function Matrix
open Function Set
noncomputable section
namespace SectorClosure
open Skein Skein.SeparatingCut Skein.DiskReading Skein.Sector.Meridian.Transport
open ParallelCore Skein.Sector Skein.SeparatingCut.Reparametrization

variable {H : BallOperations} (id0 : Reparametrization.PreservesIdentity H) (A : DottedTheory H)

namespace CapBoundary
variable {S : Ambient} (Q : GradingRule S) (J : Band)
  (l : Phases.HasCircleLogs (Set.univ : Set S.X))

def close : PhasedModule (J.α S) (J.β S) →ₗ[ℂ] LasagnaModule.ModuleOf S.orientation S.ballData :=
  (ordinaryEquiv S).symm.toLinearMap.comp (PhasedModule.forget.comp
      ((gluePhased.flip (J.below S).cls).comp (gluePhased (J.above S).cls)))

lemma close_apply (x : PhasedFilling (J.α S) (J.β S)) :
    ordinaryEquiv S (close J x.cls)=(((J.above S).glue x).glue (J.below S)).rep.cls := by unfold close; simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,LinearMap.flip_apply,gluePhased_cls,PhasedModule.forget_cls]

end CapBoundary

end SectorClosure

end

end OAI.Geometry.ExoticSphere
