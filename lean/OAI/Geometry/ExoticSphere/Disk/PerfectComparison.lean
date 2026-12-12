import OAI.Geometry.Skein.SignedDisk.Closure
import OAI.Geometry.Skein.TangleOperad.Laws

/-!
The disk comparison on perfect objects includes boundary labels and binary layout maps.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.Matching
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.BigradedDG.Morita
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.Bimodule.comp

open Skein.EnhancedSewing Skein.PhasedTangle Skein.SignedDisk Skein.TangleCategory Skein

abbrev boundaryIndex (p q : OrderedConfig) :=
  TangleOperad.Color.ofBackground (unphased (BoundarySite p q))

/-- The `TangleOperad` binary operation of a bare `BinaryPlacement` (any site). -/
abbrev binaryMap {F : TangleOperad} (P : F.OperadLaws) {A B C : Site} (d : BinaryPlacement A B C) :
    Morita.BundledCategory.Bifunctor (F.category (TangleOperad.Color.ofBackground (unphased A)))
      (F.category (TangleOperad.Color.ofBackground (unphased B)))
      (F.category (TangleOperad.Color.ofBackground (unphased C))) :=
  P.two (fun b => TangleOperad.Color.ofBackground (unphasedPair A B b))
    (TangleOperad.Color.ofBackground (unphased C)) (ordinaryBinary d)

variable {K : BallOperations} {T : TangleOperations} {S : Sector}

/-- Enhancement over all disks, intertwining layouts naturally on total H. -/
structure PerfectedComparison (V : TangleAction K T S) (F : TangleOperad) (P : F.OperadLaws) where
  put (p q : OrderedConfig) : (S.field p q) ⥤ₕ F.category (boundaryIndex p q)
  ff (p q : OrderedConfig) : (put p q).underlying.FullyFaithful
  actual {p q : OrderedConfig} (a : DiskTangle p q) :
    (F.category (boundaryIndex p q)).Isomorphic ((put p q).obj (V.obj a)) (F.objectOfTangle _ (unphasedDecoratedTangle _ a))
  layout {p q r s i j : OrderedConfig} (m : Composition V.juxtaposition p q r s i j) :
    Morita.BundledCategory.CohomologyNatIso
      ((binaryMap P m.actual).after ((put p q).tensor (put r s)))
      ((put i j).after (Morita.BundledCategory.StrictFunctor.toQuasiFunctor (m.functor S)))

namespace PerfectedComparison

variable {V : TangleAction K T S} {F : TangleOperad} {P : F.OperadLaws}
  (v : PerfectedComparison V F P)
variable {p q r s i j : OrderedConfig}

/-- Layout comparison exposed. -/
abbrev layoutMap (m : Composition V.juxtaposition p q r s i j)
    (x : S.field p q) (y : S.field r s) :
    (F.category (boundaryIndex i j)).Iso
      ((binaryMap P m.actual).obj₂ ((v.put p q).obj x) ((v.put r s).obj y))
      ((v.put i j).obj ((m.functor S).obj (x, y))) :=
  (v.layout m).app (x, y)

end PerfectedComparison
end Disk.Matching

end

end OAI.Geometry.ExoticSphere
