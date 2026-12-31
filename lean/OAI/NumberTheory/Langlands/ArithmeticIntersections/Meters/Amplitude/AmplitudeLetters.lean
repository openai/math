module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Amplitude.AmplitudeCurve
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Amplitude.AmplitudeEnd

/-!
# F-reading rebate and curve
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

namespace Amplitude

open Set Real Filter MeasureTheory Measurements Beam Cuts Epoch Lineup
open scoped Topology


variable {rawFog : UFrame ℕ} [RawFree rawFog]
variable {p : ℕ} [Fact p.Prime] {X D : Type} [Finite X] [Finite D]
variable {N : Type} [Nontrivial N] [VerticalSystem] [TestAPI] [Pricing] [Nonempty X]
variable (b : Beam p X D) (e : Epoch p N)
local notation "basic" => log (Nat.card X)
local notation "side" => log (Nat.card D)

theorem letters (σ τ) {x y : Mode} (hx : x.Ok) (hy : y.Ok) :
    Letters ((b.soften σ).clip e x) ((b.soften τ).clip e y)
      (cost b.t.a b.t.b basic side b.weight σ x)
      (cost b.t.a b.t.b basic side b.weight τ y)
      (energy b.t.a b.t.b basic side b.weight σ τ x y) where
  left := finish _ _ hx
  right := finish _ _ hy
  there := curve b e σ τ hx hy
  back := by rw [symmetric]; exact curve b e τ σ hy hx

end Amplitude
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
