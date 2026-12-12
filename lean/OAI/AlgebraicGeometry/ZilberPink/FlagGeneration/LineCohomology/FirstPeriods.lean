module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.UniformPeriods
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.ParabolicPairingSignature
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.SemialgebraicCover

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# LineCohomology theorem

Filtered first cohomology for Generation.
-/

theorem rules : Rules where
  rise M n L g c s a := by
    have h : FamilyBounds M L := ⟨a,fun j => ⟨s j,g,c,pos⟩⟩
    exact ⟨h.rise, fun j => (h.pages j).rise, h.economic_of h.moderate⟩
