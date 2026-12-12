module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.ThermalData
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.ArithmeticSpecialization
import OAI.NumberTheory.Transcendence.PeriodBounds.AvailabilityProofs

/-! Existence, via book of thermal prices. As release tail frame. -/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds VolumeComparison PriceSelection
open Grid Transport

abbrev Transport.ThermalData.ofBook {K : Type} [Field K] [NumberField K]
    {P : PeriodBounds.ExactCosts.Prices K} {U : Ultrafilter ℕ} {k : ℝ}
    (b : Book P U) (σ : K →+* ℂ) (h : 2 ≤ k) : ThermalData k :=
  let w : Wick k U := .simple (one_le_two.trans h) b.free
  { c := GateScaleOf w h (b.oil σ)
    policy := ThermalInput.broad _
    flagTemplateLaws := ⟨b.fuel_league w σ⟩
    matchedTemperature := b.fuel_melted w σ
    east := fun _ => rfl }

lemma Transport.ThermalData.nonempty {k : ℝ} (h : 2 ≤ k) : Nonempty (ThermalData k) := by
  obtain ⟨_,_,⟨c⟩⟩ := OAI.NumberTheory.Transcendence.PeriodBounds.LimitSupply.holds
  exact ⟨ofBook c.book (algebraMap _ ℂ) h⟩

namespace Grid

scoped instance : Nonempty Engine := by
  obtain ⟨s⟩ := ThermalData.nonempty le_rfl
  exact ⟨s.engine⟩

scoped instance : Nonempty Arena :=
  (inferInstance : Nonempty Engine).map Engine.arena

end Grid
end OAI.AlgebraicGeometry.ZilberPink
