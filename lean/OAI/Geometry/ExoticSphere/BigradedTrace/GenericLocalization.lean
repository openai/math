import OAI.CategoryTheory.DG.DerivedBimodule.MarkedClass
import OAI.Geometry.ExoticSphere.BigradedTrace.LabeledDiagram
import OAI.Geometry.ExoticSphere.Charge.CollarAction

/-!
Generic collar actions are specified by localization of the vacuum algebras at the chosen
denominators.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace BigradedTrace
open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex Incidence Manifold.TorusGluing OAI.CategoryTheory.DG SlotAction

open Decomposition Skein.EnhancedSewing Charge.Collar

variable {r : HeightSplitting} {P : SeamDecomposition r}
variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {b : CylinderOps}
  {R : PhasedCategories} {m : AnnularWords.Models}
  {pin : CategoryTheory.BigradedDG.Morita.DegreeZeroClass (AnnularWords.vacuumEnd m R) ()}

def rawTargets (_F : CollarData H b pin P) :
    SignedColor → CategoryTheory.BigradedDG.Morita.DGAlgebra
  | .band => AnnularWords.vacuumEnd m R
  | .vertex i _ => (portCategory P R i).endAlgebra emptyTangle

def genericTargets (F : CollarData H b pin P) :
    SignedColor → CategoryTheory.BigradedDG.Morita.DGAlgebra
  | .band => F.annular.algebra
  | .vertex i _ => (F.v i).algebra

set_option backward.isDefEq.respectTransparency false

structure GenericLocalization (F : CollarData H b pin P) where
  raw : LabeledDiagram (rawTargets F)
  generic : LabeledDiagram (genericTargets F)
  localize : DiagramMap raw generic
  slot : DerivedBimodule.Represents (localize.run .band) (F.annular.slot.endMap emptyTangle)
  vertex (i) : DerivedBimodule.Represents (localize.run (vertex i)) ((F.v i).vertex.endMap emptyTangle)
  raw_leg (i : Incidence.Seam) (l : Decomposition.IncidentSlots i) :
    (DerivedBimodule.quasiFunctorClass (raw.leg i trivial l)).onCohomology pin.val =
      ((F.v i).vertex.endEval emptyTangle (MvPolynomial.X l)).val
  turn (u) : DerivedBimodule.Represents (generic.turn u) (F.annular.turn u)
  leg (i l) : DerivedBimodule.Represents (generic.leg i trivial l) ((F.v i).leg l)

end BigradedTrace

end

end OAI.Geometry.ExoticSphere
