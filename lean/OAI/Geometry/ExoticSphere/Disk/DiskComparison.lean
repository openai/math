import OAI.Geometry.Skein.SewingOperations

/-!
We specify a fully faithful comparison compatible with disk layouts.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
namespace Disk.Matching
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.SignedDisk Skein.EnhancedSewing Skein.TangleCategory Skein

attribute [local irreducible] Morita.QuasiFunctor.compose Morita.QuasiFunctor.tensor
  Morita.QuasiFunctor.mapCohomology Morita.Bimodule.comp

variable {K : BallOperations} {T : TangleOperations} {S : Sector}

/-- Enhanced box comparison. -/
structure DiskComparison (V : TangleAction K T S) (P : TangleCategories) where

  embed (p q : OrderedConfig) : Morita.QuasiFunctor (P.C (BoundarySite p q)) (S.field p q).underlying V.obj
  fullyFaithful (p q : OrderedConfig) : (embed p q).FullyFaithful

  respectsLayout {p q r s i j : OrderedConfig} (m : Composition V.juxtaposition p q r s i j) :
    (((embed p q).tensor (embed r s)).compose (Morita.toQuasiFunctor (m.functor S))).Comparison
      ((P.binaryOp m.actual).compose (embed i j))
      (fun u => (V.chainIso m u.1 u.2).val)

end Disk.Matching

end

end OAI.Geometry.ExoticSphere
