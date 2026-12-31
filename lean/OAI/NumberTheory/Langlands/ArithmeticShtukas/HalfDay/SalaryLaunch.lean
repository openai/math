module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Ephemeris.Wage
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Exposed
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
public import OAI.ArithmeticGeometry.Langlands.LatticeModifications.Data
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Broadcast
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Settlement
import OAI.NumberTheory.Langlands.LatticeModifications.Day.GalaDay
import OAI.NumberTheory.Langlands.LatticeModifications.Day.ApplauseDay
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Reign
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.MoneyKit.CloseMoney
import OAI.NumberTheory.Langlands.LatticeModifications.Day.CargoDay

/-!
# Fireplace launch
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay

open LatticeModifications _root_.Filter Telemetry
open scoped AG.Concrete Concrete

variable [Zenith] [MintLaw] [DG.RoofLaw] [Probe.PricingAPI]

/-- Fireplace: heat and wages horizontal. -/
theorem fireplace :
    ∀ᶠ t in season, ∀ (p : Townhall t.W.toAgora t.c) (α : Preamble t.W)
      (e : Ephemeris α), e.Exposed t.d →
        e.Warm (Iris.broadcast t.g.setup t.c) ∧ e.Wage p := by
  let := Mountain.MoneyKit.proved
  filter_upwards [sale, tendsto_day.eventually Day.gala, tendsto_day.eventually Day.applause,
      tendsto_day.eventually Day.cargoAuth] with t sales gala app auth
  obtain ⟨z, imperial, sales⟩ := sales
  intro p α e ex
  refine settle ex gala ⟨t.c, z⟩ ?_ ?_ (sales p)
  · intro I J U V h
    exact app _ (t.g.strong _ h.z.hq) _ _ (p.warranty h.z.q h.z.hq) _
  · intro d hd
    exact auth _ (t.g.strong _ hd) _ _ (p.warranty d hd) z imperial

end OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
