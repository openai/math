module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Panel.FloorPacking

/-!
# Panel strip on heat
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Measurements Drawer Epoch

namespace Panel

variable {rawFog : UFrame ℕ} [RawFree rawFog]
variable {p : ℕ} [Fact p.Prime] {N : Type}

lemma strip_heat (e : Epoch p N) {J : ℕ} (P : Panel J) (X : Lab finiteKit) (M : ℝ) :
    P.strip X (fun i => e.heat (reds M i)) =
    e.base M (P.label X) := by
  simp only [strip, Wheel.spin_heat]
  exact belt_heat ..

end Panel
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
