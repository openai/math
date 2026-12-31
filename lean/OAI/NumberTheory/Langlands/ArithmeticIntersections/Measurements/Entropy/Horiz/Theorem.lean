module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.WP.Results.WP
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Treasury
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Horiz.Packet

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Horiz.Cartographer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Record
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.ChartsClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Jump
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Pipes
import OAI.ArithmeticGeometry.Langlands.BranchClosure
import OAI.NumberTheory.Langlands.PNT.Hecke

/-!
# Horizontal comparison with packets

Measurements:N:pf and N:ridge in our measurement theory.

Closure targets.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Horiz

open ArithmeticGeometry.Langlands

open _root_.Filter _root_.NumberField Thin Desk
open scoped Topology

set_option autoImplicit false

/-- Ridge comparison: uniform choices of bins, across all our
height systems and venues, indeed even across WP theories. -/
def Uniform (F : Forecast) : Prop :=
  ∀ w : Sweep, w.Valid F →
    ∃ b, w.Good b ∧ ∀ {tick : Unit} [Observer tick] [VerticalSystem] [WP.Results], Literal.Ridge w F b

lemma Uniform.ridgeLaw {lens : Unit} [Observer lens] {F : Forecast} (h : Uniform F) [VerticalSystem] [WP.Results] :
    RidgeLaw F := by
  intro w hw
  obtain ⟨b,hb,k⟩ := h w hw
  exact ⟨b,hb,k⟩

/-- Arithmetic comparison (threshold version)
and uniform ridge comparison. -/
theorem horizontal :
    (∃ F, Uniform F) ∧
    (∀ {lens : Unit} [Observer lens] [VerticalSystem] [WP.Results],
      ∀ V, Literal.Pricing V) := by
  obtain ⟨F,k⟩ := forecast_exists Ridge.charts _ arias.lower
  refine ⟨⟨F,?_⟩,fun V => Literal.pricing_of_venue V⟩
  intro w hw
  obtain ⟨b,h,a⟩ := k w hw
  refine ⟨b,h,?_⟩
  intro _ _ _ _ V land P sel acc l g hl
  have := boxBranchAPI
  have := PNT.idealTheorem
  exact a.goes (T := sel.teller hl) (arias.supply verticalContact Rain.all) land acc

end Horiz

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
