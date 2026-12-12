import OAI.CategoryTheory.HorizontalBar.MarkedFactorization
import OAI.Geometry.ExoticSphere.BigradedTrace.AnnulusTurns
import OAI.Geometry.ExoticSphere.BigradedTrace.FilteredSplitting

/-!
Handle incidence data relate the ordered leg maps to the annulus and vertex algebras at both
localizations.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace BigradedTrace
open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG

set_option backward.isDefEq.respectTransparency false

open JetCharts JetBounds AxisComparison OAI.CategoryTheory.DG.DerivedBimodule Manifold.TorusGluing
open Incidence Decomposition Skein.EnhancedSewing Charge.Collar SlotAction
open scoped OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass
attribute [local irreducible] Morita.QuasiFunctor.compose

variable {r : HeightSplitting} {P : SeamDecomposition r}
variable {H : Morita.PerfectHulls} {b : CylinderOps} {R : PhasedCategories}
  {D : AnnularWords.AnnularModel R b} {L : CurrentCharacterization}
variable {pin : Morita.DegreeZeroClass (AnnularWords.vacuumEnd D.models R) ()}
  {F : CollarData H b pin P}
variable {T : JetRealization L D} {Z : AnnularWords.AnnulusInTorus D.models}
  {j : IntegrationFiltration T Z}
variable {c : SurfaceAlgebras} {a : c.Layers} {k : GenericLocalization F}
  {m : AnnularComparison a j pin}

structure HandleEstimates (l : Morita.JetLocalizations) (p : ClassicalComparison k m)
    (s : m.LocalizedComparison) where
  localizedSlotMap : LocalizedComparison F.annular s.record
  invertsFirstJet : InvertFirstJet localizedSlotMap.slotEstimate
  groups : VertexCharts F localizedSlotMap.slotEstimate l
  localizedVertexActions : PantsLocalizations groups invertsFirstJet
  localizedTurns : CompatibleActions F.annular.turn invertsFirstJet
  sign : SignRule localizedTurns.localized
  furtherLocalization : FurtherLocalization k localizedVertexActions localizedTurns
  pair : ActionComparison furtherLocalization
  trace (i : Incidence.Seam) (h) :
    ((F.v i).vertex.endMap emptyTangle).ring ((quasiFunctorClass (p.map.run (.vertex i h))).algebraMap c.mixedTrace) =
      (groups i h).rootAction

end BigradedTrace

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace BigradedTrace
open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG

set_option backward.isDefEq.respectTransparency false

open JetCharts JetBounds OAI.CategoryTheory.DG.DerivedBimodule
open Incidence Decomposition Skein.EnhancedSewing Charge.Collar SlotAction
open scoped OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass
attribute [local irreducible] Morita.QuasiFunctor.compose

variable {r : HeightSplitting} {P : SeamDecomposition r}
variable {H : Morita.PerfectHulls} {b : CylinderOps} {R : PhasedCategories}
  {D : AnnularWords.AnnularModel R b} {L : CurrentCharacterization}
variable {pin : Morita.DegreeZeroClass (AnnularWords.vacuumEnd D.models R) ()}
  {F : CollarData H b pin P}
variable {T : JetRealization L D} {Z : AnnularWords.AnnulusInTorus D.models}
  {j : IntegrationFiltration T Z}
variable {c : SurfaceAlgebras} {a : c.Layers} {k : GenericLocalization F}
  {m : AnnularComparison a j pin}
attribute [local instance] pureDegreeLeg

structure HandleIncidence (l : Morita.JetLocalizations) (p : ClassicalComparison k m)
    (s : m.LocalizedComparison)
    extends HandleEstimates l p s where
  incidenceSquare (i hi) : IncidenceSquare a (pair.square i hi)

end BigradedTrace

end

end OAI.Geometry.ExoticSphere
