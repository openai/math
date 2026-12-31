module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIVDefs

/-!
# Leading wave: data and continuity contract

For the first returns in the long reversal, we build the approximate incoming
wave solving a phase-shifted equation. We follow the role of the parametrix
in ADS. Our route through the caustics is energy and
operator transport instead of an FIO construction.

Here is the recipe interface. Later contracts give its bounds for controlled
source and phase.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra RM

/-- Data class for leading wave. Use two bands: `hot=true` means the
harder frequencies, `hot=false` the medium ones. Work normalized: before
adding bands into the degree argument, multiply by `m`. -/
class Lamp [Request] [Design] [Scene] where
  /-- The wave used in the approximation. On the cylinder,
  projected to narrower wave-cone and frequency bands. -/
  output [UIdx] (hot : Bool) (v : Veil) (φ : ℝ → SField WaveIx) : Wave
  /-- Before tapering or projecting. We use it on an early interval. -/
  raw [UIdx] (hot : Bool) (v : Veil) (φ : ℝ → SField WaveIx) (t : ℝ) : SField WaveIx

namespace Lamp

variable [Request] [Design] [Scene] [Press] [Lamp]

/-- Basic properties at arbitrary parameters. Continuity here needs no energy hypothesis:
this helps keep the continuity argument in the degree setup separate from wave estimates.
There is no topology on the symbols of `Veil` required; use the spatial matrix entry criterion. -/
structure SimpleAt [UIdx] : Prop where
  zero (hot : Bool) (v : Veil) : output hot v 0 = 0
  finite (hot : Bool) (v : Veil) (φ : ℝ → SField WaveIx)
      (i : CIdx × WaveIx) (hi : m⁻¹ ^ 2 < lam i.1) :
    output hot v φ i = 0
  continuous {E : Type} [TopologicalSpace E]
      (hot : Bool) (v : E → Veil) (φ : E → ℝ → SField WaveIx)
      (hv : ∀ j i, Continuous (fun z : E × ℝ => ((v z.1).space z.2).get j i))
      (hφ : ∀ i, Continuous (fun z : E × ℝ => φ z.1 z.2 i))
      (i : CIdx × WaveIx) :
    Continuous (fun u => output hot (v u) (φ u) i)

end Lamp

/-- Basic properties for use at degree parameter families. -/
class LampSimple [Request] [Design] [Scene] [Press] [Lamp] : Prop where
  good : Ev Lamp.SimpleAt

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front
