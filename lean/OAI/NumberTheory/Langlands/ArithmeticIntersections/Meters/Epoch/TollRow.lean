module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Cuts.Toll
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Epoch.Coil

/-!
# Tolls along raw scales
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


open Measurements Filter
open scoped Topology

variable {rawFog : UFrame ℕ} [RawFree rawFog]
variable {p : ℕ} [Fact p.Prime] {N : Type} {r : Epoch p N}
variable {X : ℕ → Type} [∀ s, Finite (X s)]

namespace Epoch

def Fare (x y : r.Clip X) (d : ℝ) : Prop :=
  ∀ s, Cuts.Toll (r.c s) (x s) (y s) d

def Adder (x y : r.Clip X) (d : ℝ) : Prop :=
  ∃ t : ℕ → ℝ, Tendsto (fun s => t s / norming s) haze.f (𝓝 d) ∧
    ∀ s, Cuts.Toll (r.c s) (x s) (y s) (t s)

end Epoch
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
