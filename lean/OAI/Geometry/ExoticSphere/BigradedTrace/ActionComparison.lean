import OAI.Geometry.ExoticSphere.AxisComparison
import OAI.Geometry.ExoticSphere.BigradedTrace.GenericLocalization
import OAI.Geometry.ExoticSphere.BigradedTrace.JointIncidence

/-!
A further localization of the slot and vertex algebras specifies a comparison between classical and
actual actions.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace BigradedTrace
open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex Incidence Manifold.TorusGluing OAI.CategoryTheory.DG SlotAction

open Decomposition Skein.EnhancedSewing Charge.Collar JetBounds

variable {r : HeightSplitting} {P : SeamDecomposition r}
variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {b : CylinderOps}
  {R : PhasedCategories} {m : AnnularWords.Models}
  {pin : CategoryTheory.BigradedDG.Morita.DegreeZeroClass (AnnularWords.vacuumEnd m R) ()}
variable {F : CollarData H b pin P}
variable {j : SlotEstimate F.annular.algebra} {d : InvertFirstJet j}
  {l : CategoryTheory.BigradedDG.Morita.JetLocalizations}
variable {g : VertexCharts F j l}

set_option backward.isDefEq.respectTransparency false

def localizedTargets (s : PantsLocalizations g d) :
    SignedColor → CategoryTheory.BigradedDG.Morita.DGAlgebra
  | .band => d.localizedSlot.target
  | .vertex i _ => (s.localizedVertex i).target

def classicTargets (s : PantsLocalizations g d) :
    HandleColors → CategoryTheory.BigradedDG.Morita.DGAlgebra
  | .band => d.estimate.classical
  | .vertex i hi => (s.chart i hi).coefficientRing

structure FurtherLocalization (k : GenericLocalization F) (s : PantsLocalizations g d)
    (w : AxisComparison.CompatibleActions F.annular.turn d) where
  labeledDiagram : LabeledDiagram (localizedTargets s)
  localize : DiagramMap k.generic labeledDiagram
  slot : DerivedBimodule.Represents (localize.run .band) d.localizedSlot.map
  vertex (i) : DerivedBimodule.Represents (localize.run (vertex i)) (s.localizedVertex i).map
  turn (u) : DerivedBimodule.Represents (labeledDiagram.turn u) (w.localized.turn u)
  leg (i l) : DerivedBimodule.Represents (labeledDiagram.leg i trivial l) (s.leg i l)

variable {k : GenericLocalization F} {s : PantsLocalizations g d}
  {w : AxisComparison.CompatibleActions F.annular.turn d}

structure ActionComparison (t : FurtherLocalization k s w) where
  classic : LabeledDiagram (classicTargets s)
  actual : LabeledDiagram (localizedTargets s ∘ HandleColors.includeColor)
  derivedAgreement : DerivedAgreement actual t.labeledDiagram.restrictHandles
  map : DiagramMap classic actual
  c : DerivedBimodule.Represents (map.run .band) d.estimate.comparison
  represents_vertexMap (i hi) : DerivedBimodule.Represents (map.run (.vertex i hi)) (s.chart i hi).comparison
  join_classic (i hi) : DerivedBimodule.Represents (classic.join i hi) (s.chart i hi).collars
  join_actual (i hi) : DerivedBimodule.Represents (actual.join i hi) (s.chart i hi).actual

end BigradedTrace

end

end OAI.Geometry.ExoticSphere
