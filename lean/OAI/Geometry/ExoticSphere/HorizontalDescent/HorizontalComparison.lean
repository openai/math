import OAI.CategoryTheory.HorizontalBar.MarkedFactorization
import OAI.Geometry.ExoticSphere.RestorationSquare.RestorationDiagram
import OAI.Geometry.ExoticSphere.SlotAction.AlgebraAction

/-!
The horizontal comparison records the handle factorizations, slot bridges and crossing squares for
restoration.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace HorizontalDescent

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Incidence
open Decomposition Skein.EnhancedSewing AnnularWords Charge.Collar JetBounds AxisComparison
  BigradedTrace RestorationSquare SlotAction

variable {x : HeightSplitting} {P : SeamDecomposition x} {M : Models}
variable {R : PhasedCategories} {b : CylinderOps} {H : Morita.PerfectHulls}
  {pin : Morita.DegreeZeroClass (vacuumEnd M R) ()}
variable {F : CollarData H b pin P}
variable {r : SlotEstimate F.annular.algebra} {l : Morita.JetLocalizations}
variable {d : InvertFirstJet r} {g : VertexCharts F r l}
variable {k : GenericLocalization F} {s : PantsLocalizations g d}
  {w : CompatibleActions F.annular.turn d}
variable {t : FurtherLocalization k s w}

structure HorizontalComparison (pair : ActionComparison t) where
  factorizations : AxisComparisons s
  markedSquares : pair.Saddles factorizations
  bridges : w.localized.SlotBaseChange
  compatibleLegs {O : WestComplement P} {v : Slot → Sweep.TorusCollar M x.positiveBoundary}
    {N : OmissionDiagram F O v} (T : InterpretedAction k N) :
    T.algebraAction.BC → CompatibleLegs N.full ∧ CompatibleLegs N.omitted
  restorationDiagram {O : WestComplement P} {v : Slot → Sweep.TorusCollar M x.positiveBoundary}
    {N : OmissionDiagram F O v} (T : InterpretedAction k N) :
    T.algebraAction.BC → RestorationDiagram N factorizations bridges

end HorizontalDescent

end

end OAI.Geometry.ExoticSphere
