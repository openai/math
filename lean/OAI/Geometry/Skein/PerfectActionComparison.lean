import OAI.Geometry.Skein.EnhancedSewing.ForgettingPhases
import OAI.Geometry.Skein.PerfectAction
import OAI.Geometry.Skein.TangleOperad.Laws

/-!
Unary and binary operations on perfect hulls are compared with the original tangle operations and
with phase erasure.
-/

namespace OAI.Geometry.Skein.TangleOperad

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.Bimodule.comp

open EnhancedSewing PhasedTangle

variable {H : Morita.PerfectHulls} {R : PhasedCategories} {h : PhaseMode}

abbrev OperadLaws.inducedFunctorOne {F : PerfectAction H R} (P : OperadLaws F.action)
    {s t : PhasedSite h} (p : UnaryOp s t) :
    (H.hull (R.C s)).category ⥤ₕ (H.hull (R.C t)).category :=
  P.one (Color.ofBoundary s) (Color.ofBoundary t) (phasedUnary p)

abbrev OperadLaws.inducedFunctorTwo {F : PerfectAction H R} (P : OperadLaws F.action)
    {s t u : PhasedSite h} (p : BinaryOp s t u) :
    Morita.BundledCategory.Bifunctor (H.hull (R.C s)).category (H.hull (R.C t)).category
      (H.hull (R.C u)).category :=
  P.two (fun j => Color.ofBoundary (pairAt s t j)) (Color.ofBoundary u) (phasedBinary p)

namespace PerfectAction
variable (F : PerfectAction H R)

def ExtendsPhaseErasure (d : PhaseErasure R) : Prop :=
  ∀ s, F.action.forgetPhase (Color.ofBoundary s) = (H.extendMap (d.forgetPhase s)).lift

structure Comparison (P : OperadLaws F.action) where
  unaryEquiv {h : PhaseMode} {s t : PhasedSite h} (p : UnaryOp s t) :
    Morita.DerivedEquivalence (P.inducedFunctorOne p).underlying.bimodule (H.extendMap (R.one p)).lift.underlying.bimodule
  unaryAlongHull {h : PhaseMode} {s t : PhasedSite h} (p : UnaryOp s t) :
    Morita.DerivedEquivalence ((H.hull (R.C s)).inclusion.compose (P.inducedFunctorOne p).underlying).bimodule
      ((R.one p).compose (H.hull (R.C t)).inclusion).bimodule
  binaryAlongHull {h : PhaseMode} {s t u : PhasedSite h} (p : BinaryOp s t u) :
    Morita.DerivedEquivalence ((((H.hull (R.C s)).inclusion.tensor (H.hull (R.C t)).inclusion).compose (P.inducedFunctorTwo p).underlying).bimodule)
      ((R.binaryOp p).compose (H.hull (R.C u)).inclusion).bimodule

namespace Comparison

variable {F} {P : OperadLaws F.action} (c : F.Comparison P)
include c

def compareUnary {s t : PhasedSite h} (p : UnaryOp s t) :
    Morita.BundledCategory.CohomologyNatIso ((P.inducedFunctorOne p).after
        (H.hull (R.C s)).inclusionFunctor)
      ((H.hull (R.C t)).inclusionFunctor.after ⟨_, R.one p⟩) :=
  .ofDerivedIso _ _ (c.unaryAlongHull p)

def compareBinary {s t u : PhasedSite h} (p : BinaryOp s t u) :
    Morita.BundledCategory.CohomologyNatIso ((P.inducedFunctorTwo p).after
        ((H.hull (R.C s)).inclusionFunctor.tensor (H.hull (R.C t)).inclusionFunctor))
      ((H.hull (R.C u)).inclusionFunctor.after ⟨_, R.binaryOp p⟩) :=
  .ofDerivedIso _ _ (c.binaryAlongHull p)

end Comparison

end PerfectAction

end

end OAI.Geometry.Skein.TangleOperad
