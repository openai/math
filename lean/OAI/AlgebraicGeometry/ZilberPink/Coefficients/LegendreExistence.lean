module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreSystem
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendrePeriods
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendrePolarization
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.ModerateLegendre
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreGrowth
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.CuspTransvection
import OAI.NumberTheory.Transcendence.IteratedPeriods.LegendreRecovery
import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields
import OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre.Calibration
import OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre.Comparison
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FunctorialityProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.VariationProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.GeneratorsProofs

/-!
# Existence of a Legendre coefficient
-/

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients

open OAI.NumberTheory.Transcendence PeriodBounds.GeometricFamilies Cell OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre

public theorem exists_legendre : LegendreExistence := by
  intro E _
  obtain ⟨X,h⟩ := @LegendreFamily.exists_legendreSystem OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.BettiMarkingLaws.holds OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.MarkedGeneratorLaws.holds OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.GriffithsVariation.holds
    OAI.NumberTheory.Transcendence.Cell.Frames.PeriodBC.assembled OAI.NumberTheory.Transcendence.Cell.HBFinite.assembled
    OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre.Geometry.CalibrationDictionary.holds OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre.periodRecovery OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre.LocalSolutions.holds
    E ‹_›
  obtain ⟨V,g,r,p,w,f⟩ := h.coeff h.moderate
  have := OAI.NumberTheory.Transcendence.Resolution.assembled
  refine ⟨V,g,w,f,LegendreFamily.cross g (r.symm ▸ h.hasTransvection),?_⟩
  simp_rw [p]
  exact h.growth

end OAI.AlgebraicGeometry.ZilberPink.Coefficients
