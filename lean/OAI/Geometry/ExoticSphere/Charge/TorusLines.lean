import OAI.Geometry.ExoticSphere.Charge.Localization
import OAI.Geometry.ExoticSphere.SlotActions.AxialWords

/-!
The localized collar action supplies the simple lines of the torus charge decomposition.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Charge.TorusLines
open SlotAction SlotActions OAI.CategoryTheory.DG Skein.EnhancedSewing Decomposition Collar

open SlotActions.SlideInvariance in

lemma classified_lines {F : Skein.TangleOperad} {g : Annulus.MixedDiagrams.MixedEvaluation F}
    (roll : SlideInvariance.GeneratesBoth g) : GeneratesPhased g := by
  intro x
  apply (roll .lifted x).mono
  rintro _ ⟨t, ⟨ps, h⟩, rfl⟩
  rw [lit_zero g h] at h
  obtain ⟨s, rfl⟩ := h.valid.orderedSlopes
  rw [hasLabel_iff, map_zero] at h
  exact ⟨s, h⟩

variable {r : HeightSplitting} {P : SeamDecomposition r} {R : PhasedCategories}
  {O : WestComplement P}
variable {b : CylinderOps} {X : SplitDiagram (TermContext Color) DGCat}
variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls}
  {F : Skein.TangleOperad.PerfectAction H R}
variable {D : AnnularWords.AnnularModelAt R b AnnularWords.models .bare}
  {Z : AnnularWords.AnnulusInTorus AnnularWords.models}
variable {pin : CategoryTheory.BigradedDG.Morita.DegreeZeroClass
    (AnnularWords.vacuumEnd AnnularWords.models R) ()}
variable {m : PlacementData AnnularWords.models P}
variable {d : PhaseErasure R}
variable {k : GeometricRealization X R .lifted (CollarSlots.chamber O)}
variable {K : F.action.OperadLaws}
variable {T : ∀ i, VertexCharge.SeamModel P i}
variable {Q : AnnularWords.TorusModelAt D Z}

def ofStraightGeneration (p : Localization.CollarSystem (F := F) pin m d k K T Q)
    {g : Annulus.MixedDiagrams.MixedEvaluation F.action}
    (roll : SlideInvariance.GeneratesBoth g) : p.localization.ChargedRepresentatives :=
  LocalizedTranslations.extremalRepresentatives (w := p.actions)
    p.translations.localizedTranslations p.holonomy g (classified_lines roll) p.returns

end Charge.TorusLines

end

end OAI.Geometry.ExoticSphere

/-! ## Torus lines -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Charge

namespace TorusLines

def classification : Localization.collarSystem.localization.ChargedRepresentatives :=
  ofStraightGeneration Localization.collarSystem Localization.straight_stacks_generate

end TorusLines

def torusLines : Collar.TorusLines localizedCollars.annular :=
  TorusLines.classification.tiles

end Charge

end

end OAI.Geometry.ExoticSphere
