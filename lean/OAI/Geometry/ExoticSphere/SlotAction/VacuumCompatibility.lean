import OAI.CategoryTheory.DG.PointedEndomorphisms
import OAI.Geometry.ExoticSphere.Charge.LocalizedSquare
import OAI.Geometry.ExoticSphere.CollarSlots.SlotAtlas
import OAI.Geometry.ExoticSphere.SlotAction.GeometricRealization

/-!
Agreement of vacuum diagrams on both routes through the gluing square.
-/

/-! ## Deck comparison at raw vacuum -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace SlotAction

open OAI.CategoryTheory.DG _root_.CategoryTheory
open Skein.EnhancedSewing AnnularWords Decomposition Sweep Charge.Collar _root_.OAI.Geometry.ExoticSphere.SlotAction.Incidence
open Charge.ExteriorAction GluingSquare

variable {r : HeightSplitting} {p : SeamDecomposition r} {O : WestComplement p}
  {R : PhasedCategories}
variable {X : SplitDiagram (TermContext Color) DGCat}

abbrev GluingSquare.bandMap (F : SplitDiagram (TermContext Color)
      CategoryTheory.BigradedDG.Morita.DGAlgebra) (s : Incidence.Slot) :=
  (GluingSquare.signedColor F).totalMap (ContextPresentation.atom .band) GluingSquare.Bands
    (GluingSquare.Bands.total_inlet s)

abbrev GeometricRealization.ambientIdentification (k : GeometricRealization X R .lifted
      (CollarSlots.chamber O)) :
    DerivedHom (positiveAlgebra R r) ((vertexDiagram X.contextPoints.endAlgebra true).obj 1) :=
      k.label (.ambient true)

abbrev GeometricRealization.slotLabel (k : GeometricRealization X R .lifted (CollarSlots.chamber O))
    (s : Incidence.Slot) :
    DerivedHom (vacuumEnd models R) ((slotDiagram X.contextPoints.endAlgebra true).obj 1) :=
  k.label .band ≫ ho (GluingSquare.bandMap X.contextPoints.endAlgebra s)

structure VacuumCompatibility (k : GeometricRealization X R .lifted (CollarSlots.chamber O))
    (v : SlotEmbedding models p) (d : BoundaryMap R r) where
  route : DerivedBimodule.ArrowIso (ho (gluingMap X.contextPoints.endAlgebra true)) d.map
  ambient : DerivedBimodule.quasiFunctorClass (k.ambientIdentification ≫ hoEval 1 route.right.hom) = d.viaZ
  slot (s) : DerivedBimodule.quasiFunctorClass (k.slotLabel s ≫ hoEval 1 route.left.hom) = d.slotRaw v s

end SlotAction

end

end OAI.Geometry.ExoticSphere
