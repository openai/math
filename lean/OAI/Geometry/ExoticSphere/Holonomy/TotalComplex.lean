import OAI.CategoryTheory.GroupoidCoefficients.SystemsWithExcision

/-!
Under the extension hypotheses, the total Chevalley–Eilenberg diagram is extended from disks.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section
namespace Holonomy
open OAI.CategoryTheory.DG OAI.CategoryTheory.GroupoidCoefficients OAI.RepresentationTheory.Graded
  Skein.EnhancedSewing

attribute [local instance] DGCat.relativeDK

class ExtensionHypotheses : Prop extends IntegratesModels where
  wide_etching {P N : Type} [Group P] [Group N]
    {S : DilationGroup P} {R : DilationGroup N} {h : PhaseMode}
    {D : GroupoidSystem S} {B : GroupSplitting h S R}
    {A : Atlas} (s : A.Decomposable) (fine : D.HasExcision B) (k : D.Monoidal) :
    ExtendedFromDisk A (restrictToAtlas s.withDisk (D.dgDiagram B SurfaceContexts.pathGroupoids k)).activeCat

end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section
namespace Holonomy

set_option backward.isDefEq.respectTransparency false
open OAI.CategoryTheory.DG _root_.CategoryTheory OAI.CategoryTheory.GroupoidCoefficients
  OAI.RepresentationTheory.Graded OAI.CategoryTheory.FilteredDG OAI.CategoryTheory.DG.SplitDiagram
attribute [local instance] DGCat.relativeDK

theorem extendedFromDisk_aurora_total [ExtensionHypotheses]
    {D : CoefficientModule GL2Jet.dilationGroup} (e : D.SystemWithExcision)
    {A : Atlas} (s : A.Decomposable) :
    ExtendedFromDisk A ((e.pulledDiagram s.withDisk).postObj (FilteredCat.total _)).activeCat := by
  have := (WeakEq.iso (e.tail s.withDisk).hom).isIso
  apply (ExtendedFromDisk.iso_iff (derivedForget (ho (e.tail s.withDisk).hom))).mpr
  exact ExtensionHypotheses.wide_etching s e.excision e.t.monoidal

end Holonomy

end

end OAI.Geometry.ExoticSphere
