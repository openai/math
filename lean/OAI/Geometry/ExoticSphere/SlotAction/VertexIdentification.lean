import OAI.Geometry.ExoticSphere.SlotAction.AmbientIdentification
import OAI.Geometry.ExoticSphere.SlotAction.LocalizedSystem

/-!
The localized vertex identifications agree with the induced maps from band slots.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace SlotAction

open _root_.CategoryTheory OAI.CategoryTheory.DG
open SlotActions Skein.EnhancedSewing Decomposition Charge.Collar GluingSquare BigradedTrace

variable {r : HeightSplitting} {P : SeamDecomposition r} {O : WestComplement P}
  {R : PhasedCategories}
variable {X : SplitDiagram (TermContext Color) DGCat} {S : GluingSquare.Denominators X}
variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {b : CylinderOps}
  {pin : CategoryTheory.BigradedDG.Morita.DegreeZeroClass
    (AnnularWords.vacuumEnd AnnularWords.models R) ()}
variable {m : PlacementData AnnularWords.models P} {j : ForgetPhase R AnnularWords.models P}

namespace LocalizedAction

variable {k : GeometricRealization X R .lifted (CollarSlots.chamber O)}
    {sp : VacuumCharge (signedColor X) bandContext}
    (s : PhasedActions H b pin m j)
    (p : DiagramLocalization X S)
    (L : LocalizedAction k sp p.localizeVertices s.lit)
    (B : CategoryTheory.BigradedDG.Morita.FractionCalculus)

abbrev comparisonSystem (B : CategoryTheory.BigradedDG.Morita.FractionCalculus) :
    GenericLocalization s.geometricLocalization :=
  L.localizedSystem s (vertexRoots X) (vertexRoots p.V) B

def compatibleIdentification : CompatibleIdentification k p (L.comparisonSystem s p B) where
  label := (L.comparisonSystem s p B).generic.label
  iso := (L.comparisonSystem s p B).generic.iso
  anchor := rfl
  slotOperation := (L.comparisonSystem s p B).slot
  placement := (L.comparisonSystem s p B).vertex

end LocalizedAction
end SlotAction

end

end OAI.Geometry.ExoticSphere
