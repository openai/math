module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.World
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.StaticDataCompatibility

/-!
# The aperture dial

Paper III slots are groups of single-angle apertures with geometry and a
nominal launch indexed by slot. In certain slots ("weak", i.e. terminal
apertures of a recipe), we allow a dial: **one field** for that slot, on
the label-angle domain. Multiply the launch by the square root of (1 +
the dial), so the leading stress before averaging becomes affine in
the dial.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.NonlinearStack

open Analysis.AsymptoticField

variable [Scale]

/-- Coordinates for a dial (one slot). -/
abbrev Knurl (I : Type) := Banner.Z I → 𝓡

variable {I : Type}

/-- Rotation multiplier. -/
def Knurl.rotate (x : Knurl I) : Knurl I :=
  fun z => csqrt (1 + x z)

variable [Fintype I] [DecidableEq I] {J : ℕ}

namespace Banner
variable (b : Banner I J) (i : Fin (J + 1))

/-- Admissible dial input (not necessarily small). -/
structure Ratchet (x : Knurl I) : Prop extends b.Nice x where
  gated : b.Gated x
  early : b.Early i.castSucc x

/-- Permissible dial setting. -/
structure Legal (x : Knurl I) : Prop extends b.Ratchet i x where
  small : ∃ r < 1, ∀ z ∈ b.S, ‖x z‖ ≤ r

/-- Dial is pointwise analytic. -/
def DiscKnurl (x : 𝓡 → Knurl I) : Prop :=
  ∀ z ∈ b.S, Disc (fun t => x t z)

variable {b i} {x y : Knurl I}

theorem Ratchet.const (c : 𝓡) : b.Ratchet i (fun _ => c) :=
  ⟨⟨RegularOn.const c, fun _ _ _ => rfl, ‖c‖, fun _ _ => JetBound.const c⟩,
    fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

theorem Ratchet.zero : b.Ratchet i 0 := Ratchet.const 0

theorem Ratchet.one : b.Ratchet i 1 := Ratchet.const 1

theorem Ratchet.add (hx : b.Ratchet i x) (hy : b.Ratchet i y) : b.Ratchet i (x + y) where
  toNice := hx.toNice.add hy.toNice
  gated := fun p h k a g => congrArg₂ (· + ·) (hx.gated p h k a g) (hy.gated p h k a g)
  early := fun p h v w h' => congrArg₂ (· + ·) (hx.early p h v w h') (hy.early p h v w h')

theorem Ratchet.mul (hx : b.Ratchet i x) (hy : b.Ratchet i y) : b.Ratchet i (x * y) where
  toNice := hx.toNice.mul hy.toNice
  gated := fun p h k a g => congrArg₂ (· * ·) (hx.gated p h k a g) (hy.gated p h k a g)
  early := fun p h v w h' => congrArg₂ (· * ·) (hx.early p h v w h') (hy.early p h v w h')

theorem Ratchet.smul (hx : b.Ratchet i x) (c : 𝓡) : b.Ratchet i (c • x) :=
  (Ratchet.const c).mul hx

theorem Legal.zero : b.Legal i 0 :=
  ⟨.zero, 0, zero_lt_one, fun _ _ => norm_zero.le⟩

end Banner

abbrev Rack (I : Type) (J : ℕ) := Fin (J + 1) → Knurl I

end PressureFeedback.NonlinearStack

end

end OAI.MathematicalPhysics.NavierStokes
