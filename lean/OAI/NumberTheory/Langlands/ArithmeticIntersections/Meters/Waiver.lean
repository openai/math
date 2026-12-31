module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Stand.Scan

/-!
# One-way free comparison of clips (possibly different rebates)
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Measurements Patchwork Filter Epoch Cuts
open scoped Ac Topology

variable {rawFog : UFrame ℕ} [RawFree rawFog]
variable {p : ℕ} [Fact p.Prime] {N : Type} {r : Epoch p N}

open Stand
variable {S : ℕ → Type} [∀ s, Finite (S s)]

def Waived (x y : r.Clip S) : Prop :=
  ∀ J, 0 < J →
    ∃ t : ℕ → ℝ, Tendsto (fun s => t s / scale s) haze.f (𝓝 0) ∧
      ∀ᶠ s in haze.f,
        (both (r.c s) (height J s) (x s) (y s)).val.price ≤
          (both (r.c s) (height J s) (y s) (y s)).val.price +
          ((rebate y s - rebate x s + t s : ℝ) : EReal)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
