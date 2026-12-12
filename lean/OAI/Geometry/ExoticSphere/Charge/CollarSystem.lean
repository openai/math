import OAI.Geometry.ExoticSphere.SlotAction.DiagramLocalization
import OAI.Geometry.ExoticSphere.SlotAction.GeneratorCompatibility
import OAI.Geometry.ExoticSphere.SlotActions.CircleTranslations
import OAI.Geometry.ExoticSphere.SlotActions.PhaseReflection

/-!
The localized collar system records the translation, holonomy and vacuum actions used in charge
decomposition.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace Charge.Localization
open SlotAction SlotActions OAI.CategoryTheory.DG Skein.EnhancedSewing Decomposition Collar

variable {r : HeightSplitting} {P : SeamDecomposition r} {R : PhasedCategories}
  {O : WestComplement P}
variable {b : CylinderOps} {X : SplitDiagram (TermContext Color) DGCat}
variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls}
  {F : Skein.TangleOperad.PerfectAction H R}
variable {D : AnnularWords.AnnularModelAt R b AnnularWords.models .bare}
  {Z : AnnularWords.AnnulusInTorus AnnularWords.models}

structure CollarSystem
    (pin : CategoryTheory.BigradedDG.Morita.DegreeZeroClass
        (AnnularWords.vacuumEnd AnnularWords.models R) ())
    (m : PlacementData AnnularWords.models P)
    (d : PhaseErasure R)
    (k : GeometricRealization X R .lifted (CollarSlots.chamber O))
    (K : F.action.OperadLaws)
    (T : ∀ i, VertexCharge.SeamModel P i)
    (Q : AnnularWords.TorusModelAt D Z) where
  localization : PhasedActions H b pin m (rawForgetPhase AnnularWords.models P d)
  actions : ActionComparison localization K
  translations : GeometricTranslations actions.bare T
  returns : localization.GradedRetractions
  holonomy : TranslationCalibration localization.bare Q translations.raw
  vacuum : VacuumCharge (GluingSquare.signedColor X) bandContext
  denominators : DiagramLocalization X vacuum.denominators
  localizedAction : LocalizedAction k vacuum denominators.localizeVertices localization.lit

end Charge.Localization

end

end OAI.Geometry.ExoticSphere
